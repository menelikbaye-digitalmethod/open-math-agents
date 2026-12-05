import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2
import Mathlib

/-!
An independent proof of the finite chain-cover lemma.
SPDX-License-Identifier: Apache-2.0
-/

namespace OMA.ChainCover1052

lemma prime_not_dvd_prod {r : ℕ} (hr : r.Prime) (T : Finset ℕ) :
    (∀ t ∈ T, ¬ r ∣ t) → ¬ r ∣ ∏ t ∈ T, t := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      intro _
      simpa using hr.not_dvd_one
  | @insert t T ht ih =>
      intro h
      rw [Finset.prod_insert ht]
      exact hr.not_dvd_mul
        (h t (Finset.mem_insert_self _ _))
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

lemma divisor_lt {r p : ℕ} (hr3 : 3 ≤ r) (hp3 : 3 ≤ p)
    (hr : r.Prime) (hp : p.Prime) (hd : r ∣ p + 1) : r < p := by
  have hle : r ≤ p + 1 := Nat.le_of_dvd (by omega) hd
  have hne : r ≠ p := by
    intro heq
    subst r
    apply hp.not_dvd_one
    simpa using Nat.dvd_sub hd (Nat.dvd_refl p)
  have hrpar : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
  have hppar : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

lemma successor_unique (b u : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b)
    (E : u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p)
    {r p q : ℕ} (hrS : r ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (hrp : r ∣ p + 1) (hrq : r ∣ q + 1) : p = q := by
  classical
  by_contra hpq
  have hr : r.Prime := (hp r hrS).2.1
  have hr3 : 3 ≤ r := (hp r hrS).1
  have hqE : q ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm hpq, hqS⟩
  have hsquare : r * r ∣ ∏ t ∈ S, (1 + t) := by
    obtain ⟨a, ha⟩ := hrp
    obtain ⟨c, hc⟩ := hrq
    refine ⟨a * c * (∏ t ∈ (S.erase p).erase q, (1 + t)), ?_⟩
    rw [← Finset.mul_prod_erase S (fun t => 1 + t) hpS,
      ← Finset.mul_prod_erase (S.erase p) (fun t => 1 + t) hqE]
    rw [Nat.add_comm 1 p, ha, Nat.add_comm 1 q, hc]
    ring
  have hsquareR : r * r ∣ (2 * b) * ∏ t ∈ S, t := by
    rw [← E]
    exact Nat.dvd_mul_left_of_dvd hsquare u
  rw [← Finset.mul_prod_erase S (fun t => t) hrS] at hsquareR
  have hcancel : r ∣ (2 * b) * ∏ t ∈ S.erase r, t := by
    apply Nat.dvd_of_mul_dvd_mul_left hr.pos
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsquareR
  have hnot2 : ¬ r ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hnotP : ¬ r ∣ ∏ t ∈ S.erase r, t := by
    apply prime_not_dvd_prod hr
    intro t ht hd
    have htprime : t.Prime := (hp t (Finset.mem_of_mem_erase ht)).2.1
    have htr : t = r := (htprime.dvd_iff_eq hr.ne_one).mp hd
    exact (Finset.mem_erase.mp ht).1 htr
  exact (hr.not_dvd_mul (hr.not_dvd_mul hnot2 (hp r hrS).2.2) hnotP) hcancel

lemma functional_dag_cover (R : ℕ → ℕ → Prop)
    (hinc : ∀ a b, R a b → a < b) (U : Finset ℕ) :
    (∀ r ∈ U, ∀ p ∈ U, ∀ q ∈ U, R r p → R r q → p = q) →
    ∃ f : ℕ → List ℕ,
      (∀ x ∈ U, ∃ r ∈ U, (∀ q ∈ U, ¬ R q r) ∧ x ∈ r :: f r) ∧
      (∀ r ∈ U, (∀ q ∈ U, ¬ R q r) →
        (∀ x ∈ r :: f r, x ∈ U) ∧ (r :: f r).IsChain R) := by
  classical
  induction U using Finset.induction_on_min with
  | empty =>
      intro _
      refine ⟨fun _ => [], ?_, ?_⟩ <;> simp
  | insert m V hmin ih =>
      intro hfun
      obtain ⟨f, hcover, hpaths⟩ := ih
        (fun r hr p hp q hq hrp hrq =>
          hfun r (Finset.mem_insert_of_mem hr)
            p (Finset.mem_insert_of_mem hp)
            q (Finset.mem_insert_of_mem hq) hrp hrq)
      have hmroot : ∀ q ∈ insert m V, ¬ R q m := by
        intro q hq hqm
        rcases Finset.mem_insert.mp hq with hqeq | hq
        · subst q
          exact (lt_irrefl m) (hinc m m hqm)
        · exact lt_asymm (hmin q hq) (hinc q m hqm)
      have liftRoot (r : ℕ) (hr : ∀ q ∈ V, ¬ R q r) (hmr : ¬ R m r) :
          ∀ q ∈ insert m V, ¬ R q r := by
        intro q hq
        rcases Finset.mem_insert.mp hq with hqeq | hq
        · subst q
          exact hmr
        · exact hr q hq
      by_cases hex : ∃ p ∈ V, (∀ q ∈ V, ¬ R q p) ∧ R m p
      · obtain ⟨p, hp, hproot, hmp⟩ := hex
        let g : ℕ → List ℕ := fun r => if r = m then p :: f p else f r
        have gm : g m = p :: f p := by simp [g]
        have go (r : ℕ) (hrm : r ≠ m) : g r = f r := by simp [g, hrm]
        refine ⟨g, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxm | hx
          · subst x
            exact ⟨m, Finset.mem_insert_self _ _, hmroot, by simp⟩
          · obtain ⟨r, hr, hrroot, hxr⟩ := hcover x hx
            by_cases hmr : R m r
            · have hrp : r = p := hfun m (Finset.mem_insert_self _ _)
                r (Finset.mem_insert_of_mem hr)
                p (Finset.mem_insert_of_mem hp) hmr hmp
              subst r
              refine ⟨m, Finset.mem_insert_self _ _, hmroot, ?_⟩
              rw [gm]
              exact List.mem_cons_of_mem _ hxr
            · refine ⟨r, Finset.mem_insert_of_mem hr, liftRoot r hrroot hmr, ?_⟩
              rw [go r (ne_of_gt (hmin r hr))]
              exact hxr
        · intro r hr hrroot
          by_cases hrm : r = m
          · subst r
            rw [gm]
            obtain ⟨hmem, hchain⟩ := hpaths p hp hproot
            constructor
            · intro x hx
              rcases List.mem_cons.mp hx with hxm | hx
              · subst x
                exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hmem x hx)
            · exact (List.isChain_cons_iff R m (p :: f p)).2
                (Or.inr ⟨p, f p, hmp, hchain, rfl⟩)
          · rw [go r hrm]
            have hrV : r ∈ V := (Finset.mem_insert.mp hr).resolve_left hrm
            obtain ⟨hmem, hchain⟩ := hpaths r hrV
              (fun q hq => hrroot q (Finset.mem_insert_of_mem hq))
            exact ⟨fun x hx => Finset.mem_insert_of_mem (hmem x hx), hchain⟩
      · let g : ℕ → List ℕ := fun r => if r = m then [] else f r
        have gm : g m = [] := by simp [g]
        have go (r : ℕ) (hrm : r ≠ m) : g r = f r := by simp [g, hrm]
        refine ⟨g, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxm | hx
          · subst x
            exact ⟨m, Finset.mem_insert_self _ _, hmroot, by simp⟩
          · obtain ⟨r, hr, hrroot, hxr⟩ := hcover x hx
            have hmr : ¬ R m r := fun h => hex ⟨r, hr, hrroot, h⟩
            refine ⟨r, Finset.mem_insert_of_mem hr, liftRoot r hrroot hmr, ?_⟩
            rw [go r (ne_of_gt (hmin r hr))]
            exact hxr
        · intro r hr hrroot
          by_cases hrm : r = m
          · subst r
            rw [gm]
            constructor
            · intro x hx
              have hxm : x = m := by simpa using hx
              subst x
              exact Finset.mem_insert_self _ _
            · exact List.isChain_singleton m
          · rw [go r hrm]
            have hrV : r ∈ V := (Finset.mem_insert.mp hr).resolve_left hrm
            obtain ⟨hmem, hchain⟩ := hpaths r hrV
              (fun q hq => hrroot q (Finset.mem_insert_of_mem hq))
            exact ⟨fun x hx => Finset.mem_insert_of_mem (hmem x hx), hchain⟩

end OMA.ChainCover1052

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2.H3 := by
  classical
  intro b u S U _hb hUS hp E
  let R : ℕ → ℕ → Prop := fun q p => q < p ∧ q ∣ p + 1
  have hinc : ∀ q p, R q p → q < p := fun _ _ h => h.1
  have hfun : ∀ r ∈ U, ∀ p ∈ U, ∀ q ∈ U, R r p → R r q → p = q := by
    intro r hr p hpU q hqU hrp hrq
    exact OMA.ChainCover1052.successor_unique b u S hp E
      (hUS hr) (hUS hpU) (hUS hqU) hrp.2 hrq.2
  obtain ⟨f, hcover, hpaths⟩ :=
    OMA.ChainCover1052.functional_dag_cover R hinc U hfun
  refine ⟨fun r => r :: f r, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, hroot, hxr⟩ := hcover x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, List.mem_toFinset.mpr hxr⟩
    intro q hq hqr
    apply hroot q hq
    exact ⟨OMA.ChainCover1052.divisor_lt
      (hp q (hUS hq)).1 (hp r (hUS hr)).1
      (hp q (hUS hq)).2.1 (hp r (hUS hr)).2.1 hqr, hqr⟩
  · intro r hr
    obtain ⟨hrU, hrroot⟩ := Finset.mem_filter.mp hr
    exact hpaths r hrU (fun q hq hqr => hrroot q hq hqr.2)
