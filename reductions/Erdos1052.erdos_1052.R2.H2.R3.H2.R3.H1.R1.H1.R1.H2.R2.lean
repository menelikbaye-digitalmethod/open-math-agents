import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H2
-- Credit: @remuonageru

/-! A complete bound for the direct seed count on odd squareful cores through one
million. Fixed-source capacities give 65 candidates. Finite charged forests and
Gaussian source allocations bound a by 198 for all of them. The residual count
retains the two large-core cases according to divisibility by three.

The supply argument and shift forests follow adammcarter's work; the dyadic
component bound is adapted from futurum-dev (PR 65946) and the component
construction and tail bound from VestigeClub (PR 46557). The Gaussian and dyadic estimates reuse work of dogaozden, TexanJimBo
(PR 59230), and earlier fixed-core reductions. The finite certificates here are checked by the Lean kernel. -/

/- The dyadic component estimate is adapted from futurum-dev's proof in PR
65946. The forest traversal and balance are due to adammcarter; the component
construction and tail bound follow VestigeClub's PR 46557. -/
namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
end OMA.LayerBudget

namespace OMA.ResidualClosure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  obtain ⟨step,seed,_⟩ := OMA.LayerBudget.Generic.facts (N:=c.primeFactors) ord
    (fun p pp d=>Nat.mem_primeFactors.mpr ⟨pp,d,hc.ne'⟩) eq
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact seed q qp q2 qc d
  · apply step q qp q2 qc y _ d
    by_contra ys
    exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,ys⟩))

/-- Reduce the exact balance by the common divisor of the two fixed products.
The remaining ordinary primes avoid every prime of the reduced core. -/
theorem normalize {V k U c : ℕ} (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (sub : T⊆S) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let g := N.gcd D
    let X := N/g
    let h := D/g
    0<h ∧ h≤X ∧ (∀q∈S\T,q.Prime ∧ q≠2 ∧ ¬q∣h) ∧
      V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) := by
  classical
  intro N D g X h
  have dp : 0<D := Nat.mul_pos hc (Finset.prod_pos (fun q t=>(ord q (sub t)).1.pos))
  have nd : D≤N := Nat.mul_le_mul cu (Finset.prod_le_prod' (fun q _=>Nat.le_succ q))
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g∣D := Nat.gcd_dvd_right .. 
  have gn : g∣N := Nat.gcd_dvd_left ..
  have dh : h*g=D := Nat.div_mul_cancel gd
  have nx : X*g=N := Nat.div_mul_cancel gn
  refine ⟨Nat.div_pos (Nat.le_of_dvd dp gd) gp,Nat.div_le_div_right nd,?_,?_⟩
  · intro q mem
    obtain ⟨qs,qt⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨pp,q2,qc⟩ := ord q qs
    refine ⟨pp,q2,fun div=>?_⟩
    have dd : q∣D := div.trans (dh ▸ dvd_mul_right h g)
    rcases pp.dvd_mul.mp dd with bad | d
    · exact qc bad
    · obtain ⟨r,rt,qr⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (ord r (sub rt)).1).mp qr
      exact qt (eq ▸ rt)
  · apply Nat.eq_of_mul_eq_mul_right gp
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ=>q)] at flat
    calc _ = V*(X*g)*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(h*g)*(∏q∈S\T,q) := by rw [nx,dh]; dsimp [N,D]; linear_combination flat
         _ = _ := by ring

end OMA.ResidualClosure

namespace OMA.ResidualClosure
open Finset

theorem extract {c U B a X d : ℕ} {S T F : Finset ℕ}
    (hc : 0<c) (cu : c≤U) (bp : 0<B) (seed : B∣2^a+1)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q))
    (ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣B*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    (cf : ∀q∈F,q∣c ∨ q∈T)
    (num : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); N/N.gcd D=X)
    (den : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); D/N.gcd D=B*d) :
    ∃ Q : Finset ℕ, ∃ C : ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d) ∧ (∀q∈Q,q∉F) ∧
      C*(∏q∈Q,(q+1))=2^(a+1)*d*(∏q∈Q,q) ∧
      (∏q∈Q,(1+1/(q:ℚ)))*((2^a:ℕ)+1:ℚ)*X=(2^a:ℕ)*(2*B*d:ℕ) := by
  classical
  have sub := support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨qp,n2,off,force⟩ := ct q qt
    exact ⟨qp,n2,off,force.imp (fun h=>h.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨_,_,ord',eq⟩ := normalize hc cu ord flat sub
  dsimp only at num den
  rw [den] at ord'
  rw [num,den] at eq
  let Q:=S\T
  obtain ⟨z,hz⟩:=seed
  refine ⟨Q,z*X,fun q h=>⟨(ord' q h).1,(ord' q h).2.1,fun dv=>(ord' q h).2.2 (dvd_mul_of_dvd_right dv _)⟩,?_,?_,?_⟩
  · intro q h inF
    rcases cf q inF with dv|mem
    · exact (ord q (mem_sdiff.mp h).1).2.2 dv
    · exact (mem_sdiff.mp h).2 mem
  · apply Nat.eq_of_mul_eq_mul_left bp
    rw [hz] at eq
    dsimp only [Q]
    linear_combination eq
  · have pq : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(ord' q h).1.pos)
    have raw : ((2^a:ℕ)+1:ℚ)*X*(∏q∈Q,(q+1):ℕ)=(2^a:ℕ)*(2*B*d:ℕ)*(∏q∈Q,q:ℕ) := by
      have eq' : (2^a+1)*X*(∏q∈Q,(q+1))=2^a*(2*B*d)*(∏q∈Q,q) := by
        rw [pow_succ] at eq
        dsimp only [Q]; linear_combination eq
      exact_mod_cast eq'
    rw [OMA.LayerBudget.abundance (T:=Q) (fun q h=>(ord' q h).1)]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff pq.ne']
    linear_combination raw

end OMA.ResidualClosure

namespace OMA.LayerBudget
open Finset
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

end OMA.LayerBudget

/- Remove a known prefix and cancel its spent core and ordinary factors. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem peel {d C t : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (sub : P⊆Q) :
    let W := ∏q∈P,(q+1)
    let A := P.filter (fun r=>∀q∈P,¬r∣q+1)
    let X := Q\P
    ∃C', C'*(∏q∈X,(q+1))=2^t*((d/d.gcd W)*(∏r∈A,r))*(∏q∈X,q) := by
  classical
  intro W A X
  let G := d.gcd W
  let Y := P\A
  let B := ∏r∈Y,r
  have ap : A⊆P := filter_subset .. 
  have wp : W≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
  have gp : 0<G := Nat.gcd_pos_of_pos_left W dp
  have bp : 0<B := prod_pos (fun r h=>(ord r (sub (mem_sdiff.mp h).1)).1.pos)
  have ys : Y⊆W.primeFactors := by
    intro r hr
    obtain ⟨rp,no⟩ := mem_sdiff.mp hr
    by_contra out
    apply no
    refine mem_filter.mpr ⟨rp,?_⟩
    intro q hq dv
    exact out (Nat.mem_primeFactors.mpr ⟨(ord r (sub rp)).1,dv.trans (dvd_prod_of_mem (fun n:ℕ=>n+1) hq),wp⟩)
  have bw : B∣W := (prod_dvd_prod_of_subset Y W.primeFactors id ys).trans W.prod_primeFactors_dvd
  have cop : Nat.Coprime G B := Nat.Coprime.prod_right (fun r h=>
    ((ord r (sub (mem_sdiff.mp h).1)).1.coprime_iff_not_dvd.mpr (fun dv=>(ord r (sub (mem_sdiff.mp h).1)).2.2
      (dv.trans (Nat.gcd_dvd_left d W)))).symm)
  obtain ⟨V,hV⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right d W) bw
  refine ⟨C*V,?_⟩
  have splitw : (∏q∈X,(q+1))*W=(∏q∈Q,(q+1)) := prod_sdiff sub
  have splito : (∏q∈X,q)*(∏q∈P,q)=(∏q∈Q,q) := prod_sdiff sub
  have prodp : B*(∏r∈A,r)=(∏r∈P,r) := prod_sdiff ap
  have fd : d/G*G=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d W)
  apply Nat.eq_of_mul_eq_mul_left (mul_pos gp bp)
  rw [←splitw,←splito,←prodp,hV] at flat
  calc
    _ = C*((∏q∈X,(q+1))*(G*B*V)) := by ring
    _ = _ := flat
    _ = _ := by nth_rw 1 [←fd]; ring
end OMA.MultiPrimePrefix

/- Enumerate the first remaining prime after a prefix. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem next_form {d C t b q : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀r∈Q,r.Prime ∧ r≠2 ∧ ¬r∣d)
    (flat : C*(∏r∈Q,(r+1))=2^t*d*(∏r∈Q,r)) (pref : Q.filter (fun r=>r≤b)=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) :
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    ∃I∈A.powerset,∃δ,δ∣d/d.gcd W ∧ ∃j≤Nat.log 2 (q+1), q+1=2^j*δ*(∏r∈I,r) := by
  classical
  intro W A
  let X := Q\P
  let n := q+1
  let z := ordCompl[2] n
  let j := n.factorization 2
  let k := (d/d.gcd W)*(∏r∈A,r)
  have psub : P⊆Q := pref ▸ filter_subset .. 
  have ap : A⊆P := filter_subset ..
  have xp : ∀r∈X,b<r := by
    intro r h; by_contra! le
    exact (mem_sdiff.mp h).2 (pref ▸ mem_filter.mpr ⟨(mem_sdiff.mp h).1,le⟩)
  have qx : q∈X := mem_sdiff.mpr ⟨qm,fun h=>by have := (mem_filter.mp (pref.symm ▸ h : q∈Q.filter (fun r=>r≤b))).2; omega⟩
  obtain ⟨V,bal⟩ := peel dp ord flat psub
  change V*(∏r∈X,(r+1))=2^t*k*(∏r∈X,r) at bal
  have np : n≠0 := by dsimp [n]; omega
  have zp : 0<z := Nat.ordCompl_pos 2 np
  have eq : 2^j*z=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have oo := Nat.odd_iff.mp ((ord q qm).1.odd_of_ne_two (ord q qm).2.1)
  have two : 2∣n := by dsimp [n]; omega
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd np two
  have top : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) jp
  have zz : z<q := by
    have := (Nat.mul_le_mul_right z top).trans_eq eq
    have := (ord q qm).1.one_lt; dsimp [n] at *; omega
  have cop : Nat.Coprime z ((2^t)*(∏r∈X,r)) :=
    ((Nat.coprime_ordCompl Nat.prime_two np).symm.pow_right t).mul_right (Nat.Coprime.prod_right (fun r h=>
      ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (fun dv=>by
        have := Nat.le_of_dvd zp dv; have := first r (mem_sdiff.mp h).1 (xp r h); omega)).symm))
  have divides := ((Nat.ordCompl_dvd n 2).trans (dvd_prod_of_mem (fun r:ℕ=>r+1) qx)).mul_left V
  rw [bal] at divides
  change z∣2^t*k*(∏r∈X,r) at divides
  have zk : z∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using divides)
  obtain ⟨δ,v,hd,hv,split⟩ := exists_dvd_and_dvd_of_dvd_mul zk
  have pr (r : ℕ) (h : r∈A) : r.Prime := (ord r (psub (ap h))).1
  have square : Squarefree (∏r∈A,r) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun r hr s hs ne=>?_) (fun r h=>(pr r h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr r hr) (pr s hs)).mpr ne)
  have vin : v.primeFactors⊆A := by
    rw [←Nat.primeFactors_prod pr]
    exact Nat.primeFactors_mono hv (prod_ne_zero_iff.mpr (fun r h=>(pr r h).ne_zero))
  refine ⟨v.primeFactors,mem_powerset.mpr vin,δ,hd,j,Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)),?_⟩
  rw [Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd hv),mul_assoc,←split]
  exact eq.symm
end OMA.MultiPrimePrefix

/- Bound all large paths in a charged forest by the total remaining multiplicity. -/
namespace OMA.MultiPrimePrefix
open Finset OMA.LayerBudget

private theorem length_mul {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul a0 b0

private theorem prime_product_length {α : Type*} {N : Finset α} {g : α→ℕ} (pr : ∀q∈N,(g q).Prime) :
    (∏q∈N,g q).primeFactorsList.length=N.card := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert x N h ih =>
    rw [prod_insert h,card_insert_of_notMem h]
    have xp := pr x (mem_insert_self ..)
    have np (q : α) (h : q∈N) := pr q (mem_insert_of_mem h)
    rw [length_mul xp.ne_zero (Finset.prod_ne_zero_iff.mpr (fun q h=>(np q h).ne_zero))]
    rw [Nat.primeFactorsList_prime xp,ih np]; simp [add_comm]

theorem large_tail {C t k B b : ℕ} {X : Finset ℕ} (kp : 0<k) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B)
    (pr : ∀q∈X,q.Prime ∧ q≠2) (above : ∀q∈X,B<q)
    (unique : ∀r∈X,∀q∈X,∀s∈X,r∣q+1 → r∣s+1 → q=s)
    (flat : C*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q)) :
    (∏q∈X,(1+1/(q:ℚ)))≤(((B:ℚ)+1)/((B:ℚ)-1))^k.primeFactorsList.length*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p hp).1.pos)
    (fun p hp hc=>by
      have le := two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (pr _ hc).1.two_le; omega)
    (fun p hp q hq hc he=>unique _ hc p hp q hq (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc=>B_step (pr _ hc).1.two_le
      (two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have one : g q=1 := by by_contra ne; exact nq (mem_filter.mpr ⟨ql,ne⟩)
    exact ⟨(pr q (lx ql)).1,size.trans_lt (above q (lx ql)),
      two_pow_of_no_odd_prime (fun r rp n2 dv=>Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))⟩)
  have gp (q : ℕ) (hq : q∈N) : (g q).Prime ∧ g q≠2 ∧ g q∉X := by
    obtain ⟨ql,one⟩ := mem_filter.mp hq
    exact ⟨((hg q).2.2.1 one).1,((hg q).2.2.1 one).2.1,(mem_filter.mp ql).2⟩
  let V := ∏q∈N,g q
  have cop : Nat.Coprime V ((2^t)*(∏q∈X,q)) := Nat.Coprime.prod_left (fun q h=>
    (((Nat.coprime_primes (gp q h).1 Nat.prime_two).mpr (gp q h).2.1).pow_right t).mul_right
    (Nat.Coprime.prod_right (fun r hr=>(Nat.coprime_primes (gp q h).1 (pr r hr).1).mpr (fun e=>(gp q h).2.2 (e ▸ hr)))))
  have vcost : V∣∏q∈X,(q+1) := (Finset.prod_dvd_prod_of_dvd (s:=N) g (fun q:ℕ=>q+1) (fun q _=>(hg q).1)).trans
    (prod_dvd_prod_of_subset N X (fun q:ℕ=>q+1) (nl.trans lx))
  have rhs := vcost.mul_left C
  rw [flat] at rhs
  have vk : V∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using rhs)
  have vlen : V.primeFactorsList.length=N.card := prime_product_length (fun q h=>(gp q h).1)
  have count : N.card≤k.primeFactorsList.length := by
    obtain ⟨w,hw⟩ := vk
    have wp : w≠0 := by intro e; rw [hw,e,mul_zero] at kp; omega
    rw [hw,length_mul (prod_ne_zero_iff.mpr (fun q h=>(gp q h).1.ne_zero)) wp,
      vlen]
    omega
  have b2 : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have base : 1≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := by
    have k : (2:ℚ)≤B := by exact_mod_cast b2
    apply (le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mpr; linarith
  have pos (q : ℕ) (hq : q∈X) : 0≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := by
    have k : (1:ℚ)<q := by exact_mod_cast (pr q hq).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have top : (∏q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q)≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^(k.primeFactorsList.length) := calc
    _ ≤ ∏_q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := prod_le_prod (fun q h=>pos q (lx (nl h)))
      (fun q h=>B_anti b2 (above q (lx (nl h))).le)
    _ = (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^N.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ base count
  have all : (∏q∈X,(1+1/(q:ℚ)))≤(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (k.primeFactorsList.length) := by
    apply path.trans
    rw [←prod_sdiff nl (f:=(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
    exact mul_le_mul top leaf (prod_nonneg (fun q h=>pos q (lx (mem_sdiff.mp h).1)))
      (pow_nonneg (zero_le_one.trans base) _)
  exact all

/-- Finite-prefix tail with one slot for every unused ordinary child and
one slot for every residual prime factor counted with multiplicity. -/
theorem tail {d C t b B : ℕ} {Q : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B) :
    let P := Q.filter (fun r=>r≤B)
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^((d/d.gcd W).primeFactorsList.length+A.card)*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) := by
  classical
  intro P W A
  let X := Q\P
  let v := d/d.gcd W
  let a := ∏r∈A,r
  let k := v*a
  have ps : P⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have asub : A⊆P := filter_subset ..
  have gd : d.gcd W∣d := Nat.gcd_dvd_left .. 
  have vp : v≠0 := by apply Nat.ne_of_gt; exact Nat.div_pos (Nat.le_of_dvd dp gd) (Nat.gcd_pos_of_pos_left W dp)
  have ap : a≠0 := prod_ne_zero_iff.mpr (fun r h=>(ord r (ps (asub h))).1.ne_zero)
  have kp : 0<k := Nat.pos_of_ne_zero (mul_ne_zero vp ap)
  have kl : k.primeFactorsList.length=v.primeFactorsList.length+A.card := by
    rw [length_mul vp ap,prime_product_length (fun r h=>(ord r (ps (asub h))).1)]
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨qs,no⟩ := mem_sdiff.mp h
    by_contra! le; exact no (mem_filter.mpr ⟨qs,le⟩)
  obtain ⟨V,bal⟩ := peel dp ord flat ps
  change V*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q) at bal
  have pr q (h : q∈Q) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (rd : r∣d) : r∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,dp.ne'⟩
  obtain ⟨_,_,uni,_,_,_,_,_⟩ := Generic.facts (V:=C) (K':=1) pr ker (by simpa using flat)
  have unique (r : ℕ) (hr : r∈X) := uni r (ord r (xs hr)).1 (ord r (xs hr)).2.1 (fun h=>(ord r (xs hr)).2.2 (Nat.dvd_of_mem_primeFactors h))
  have result := large_tail kp odd b3 size (fun q h=>pr q (xs h)) above (fun r hr q hq s hs=>unique r hr q (xs hq) s (xs hs)) bal
  rw [kl] at result
  rw [←prod_sdiff ps (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm]
  exact mul_le_mul_of_nonneg_left result (prod_nonneg fun _ _=>by positivity)

end OMA.MultiPrimePrefix

/- Finite candidate checks for arbitrary charged forest components. -/
namespace OMA.MultiPrimePrefix
open Finset

/-- A computed bound forces a next prime. Enumerate divisors of the
remaining core and subsets of the ordinary roots still available. -/
theorem branch {d C t b B n J : ℕ} {Q P A F R : Finset ℕ} {rem : ℕ} {lo : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (pref : Q.filter (fun r=>r≤b)=P)
    (aEq : P.filter (fun r=>∀s∈P,¬r∣s+1)=A)
    (left : d/d.gcd (∏r∈P,(r+1))=rem) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J)
    (small : (∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo)
    (checked : ∀I∈A.powerset,∀δ∈rem.divisors,∀j∈range (J+1), let q := 2^j*δ*(∏r∈I,r)-1
      b<q → q≤B → q∉F → q∉R → ¬q.Prime) :
    ∃q∈R,Q.filter (fun r=>r≤q)=insert q P := by
  classical
  have non : (Q.filter (fun q=>b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : Q.filter (fun r=>r≤B)=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q=>b<q ∧ q≤B) := mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h=>⟨h.1,h.2.trans rise⟩
    have ub := tail dp ord flat on nmin cut
    dsimp only at ub
    rw [same,aEq,left] at ub
    exact (not_lt_of_ge (lower.trans ub)) small
  let q := (Q.filter (fun q=>b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,δ,dl,j,jl,shape⟩ := next_form dp ord flat pref inQ bq first
  have remp : 0<rem := left ▸ Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ dp)
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    rw [left] at dl
    have jj := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*δ*(∏r∈I,r)-1=q := by omega
    have ck := checked I im δ (Nat.mem_divisors.mpr ⟨dl,remp.ne'⟩) j (mem_range.mpr (by omega))
    dsimp only at ck; rw [s] at ck
    exact ck bq qB (off q inQ) nmem (ord q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [mem_filter,mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩
end OMA.MultiPrimePrefix

/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem factor_divisors {ds : List ℕ} (pr : ∀p∈ds,p.Prime) {v : ℕ} (dv : v∣ds.prod) :
    v∈ds.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1} := by
  induction ds generalizing v with
  | nil => simpa using Nat.eq_one_of_dvd_one dv
  | cons p ps ih =>
    obtain ⟨a,b,ap,bp,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show v∣p*ps.prod from dv)
    have bm := ih (fun r h=>pr r (List.mem_cons_of_mem _ h)) bp
    rcases (pr p (List.mem_cons_self ..)).eq_one_or_self_of_dvd a ap with rfl|rfl
    · simpa only [one_mul,List.foldr_cons] using mem_union_left _ bm
    · exact mem_union_right _ (mem_image.mpr ⟨_,bm,rfl⟩)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem fast_table {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (rows : List (ℕ×List ℕ)) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)
        decide (b<q → q≤B → q∉F → ¬q∣d → ab P*(1+1/(q:ℚ))≤hi → q∉row.2 →
          reject=true ∨ ¬q.Prime)
      let exps (I : Finset ℕ) (δ : ℕ) : Bool := (List.range (Nat.log 2 (B+1)+1)).all (test I δ)
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    rows.foldlM step [(start,P₀)]=some [] → False := by
  intro ab check step
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have go (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some []) : False := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some [] at cert
      have eq := Option.some.inj cert
      simp [eq] at todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                rcases ck I hiI δ dd j (mem_range.mp hj) bq qB outside (fun h=>rest (Or.inl h))
                  (le_of_not_gt (fun h=>rest (Or.inr h))) (fun h=>nmem (List.mem_toFinset.mpr h)) with fact|np
                · obtain ⟨v,_,v1,vq,vd⟩:=fact
                  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) v1 vq
                · exact np)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  exact fun proof=>go _ ⟨_,List.mem_singleton_self _,initial⟩ proof
end OMA.MultiPrimePrefix

namespace OMA.MultiPrimePrefix
open Finset

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem blocks {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (chunks : List (List (ℕ×List ℕ))) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)
        decide (b<q → q≤B → q∉F → ¬q∣d → ab P*(1+1/(q:ℚ))≤hi → q∉row.2 →
          reject=true ∨ ¬q.Prime)
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        if B+1<δ*(∏r∈I,r) then true else (List.range (Nat.log 2 (B+1)+1)).all (test I δ)
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    let init := [(start,P₀)]
    chunks.foldl jump init=[] →
    (∀i : ℕ, i<chunks.length →
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init)) →
    False := by
  intro ab check step raw jump init ending tests
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have reach (rows : List (ℕ×List ℕ)) (finish : List (ℕ×Finset ℕ)) (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some finish) : ∃z∈finish,possible z := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some finish at cert
      have eq := Option.some.inj cert
      exact eq ▸ todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                have basele : δ*(∏r∈I,r)≤B+1 := by
                  have m := Nat.mul_le_mul_right (δ*(∏r∈I,r)) (Nat.one_le_two_pow (n:=j))
                  dsimp only [q] at qB
                  rw [mul_assoc] at qB
                  omega
                have tested := ck I hiI δ dd
                change δ*(∏r∈I,r)≤row.1+1 at basele
                rw [if_neg (not_lt_of_ge basele)] at tested
                simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tested
                rcases tested j (mem_range.mp hj) bq qB outside (fun h=>rest (Or.inl h))
                  (le_of_not_gt (fun h=>rest (Or.inr h))) (fun h=>nmem (List.mem_toFinset.mpr h)) with fact|np
                · obtain ⟨v,_,v1,vq,vd⟩:=fact
                  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) v1 vq
                · exact np)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  have finish (bs : List (List (ℕ×List ℕ))) (st : List (ℕ×Finset ℕ)) (has : ∃z∈st,possible z)
      (last : bs.foldl jump st=[]) (ok : ∀i : ℕ, i<bs.length →
        (bs[i]!).foldlM step ((bs.take i).foldl jump st)=some ((bs.take (i+1)).foldl jump st)) : False := by
    induction bs generalizing st with
    | nil => change st=[] at last; subst st; simp at has
    | cons chunk bs ih =>
      have first := ok 0 (by simp)
      change chunk.foldlM step st=some (jump st chunk) at first
      apply ih (jump st chunk) (reach chunk _ st has first) last
      intro i hi
      have next := ok (i+1) (by simp [hi])
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.foldl_cons] using next
  exact finish chunks init ⟨_,List.mem_singleton_self _,initial⟩ ending tests
end OMA.MultiPrimePrefix

/- Transfer a finite prefix certificate for a residual odd denominator to the original exponent. -/
namespace OMA.MultiCensus
open Finset

theorem original {c U X d E a : ℕ} {S T F : Finset ℕ} (hc : 0<c) (cu : c≤U) (xp : 0<X)
    (ar : a%4=2) (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q))
    (ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    (cf : ∀q∈F,q∣c ∨ q∈T)
    (num : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); N/N.gcd D=X)
    (den : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); D/N.gcd D=5*d)
    (gap : ∀ {Q : Finset ℕ} {C t : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d) →
      C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q) → (∀q∈Q,q∉F) →
      (10*(d:ℚ)/X)*(2^E/(2^E+1))≤∏q∈Q,(1+1/(q:ℚ)) →
      (∏q∈Q,(1+1/(q:ℚ)))≤10*(d:ℚ)/X → False) : a<E := by
  by_contra! large
  let l:=a/4
  have odd : Odd (2*l+1) := ⟨l,rfl⟩
  have seed : 5∣2^a+1 := by
    rw [show a=2*(2*l+1) by dsimp [l]; omega,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨Q,C,pr,off,eq,rat⟩ := OMA.ResidualClosure.extract hc cu (by decide : 0<5) seed ord flat ct cf num den
  let y : ℚ := ((2^a:ℕ):ℚ)
  let z : ℚ := 2^E
  let H : ℚ := 10*(d:ℚ)/X
  let A := ∏q∈Q,(1+1/(q:ℚ))
  have x0 : (X:ℚ)≠0 := Nat.cast_ne_zero.mpr xp.ne'
  have y0 : 0<y+1 := by dsimp [y]; positivity
  have z0 : 0<z+1 := by dsimp [z]; positivity
  have yz : z≤y := by dsimp [z,y]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) large
  have mass : A*(y+1)*X=y*(10*d) := by
    simpa only [A,y,Nat.cast_mul,Nat.cast_ofNat,show (2:ℚ)*5=10 by norm_num] using rat
  have ae : A=H*(y/(y+1)) := by
    dsimp only [H]
    field_simp [x0,y0.ne']
    nlinarith only [mass]
  apply gap pr eq off
  · change H*(z/(z+1))≤A
    rw [ae]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [H]; positivity)
    exact (div_le_div_iff₀ z0 y0).mpr (by linarith)
  · change A≤H
    rw [ae]
    exact mul_le_of_le_one_right (by dsimp [H]; positivity) ((div_le_one y0).mpr (by linarith))

theorem initial {Q : Finset ℕ} (prime : ∀q∈Q,q.Prime ∧ q≠2) : Q.filter (fun r=>r≤2)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hq,le⟩ := mem_filter.mp h
  exact (prime q hq).2 (le_antisymm le (prime q hq).1.two_le)
end OMA.MultiCensus

namespace OMA.MultiPrimePrefix
open Finset
/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem segment_by {d C t : ℕ} {Q F : Finset ℕ} {reject : ℕ→Bool} {init done : List (ℕ×Finset ℕ)} {lo hi : ℚ}
    (sound : ∀q,reject q=true→¬q.Prime) (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : ∃z∈init,Q.filter (fun r=>r≤z.1)=z.2)
    (ending : ¬∃z∈done,Q.filter (fun r=>r≤z.1)=z.2) (chunks : List (List (ℕ×List ℕ))) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        decide (b<q → q≤B → q∉F → ¬q∣d → q∉row.2 → reject q=false →
          hi<ab P*(1+1/(q:ℚ)))
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        let base := δ*(∏r∈I,r)
        let lo := Nat.log 2 ((b+1)/base)
        let high := Nat.log 2 ((B+1)/base)
        if B+1<base then true else (List.range (high+1-lo)).all (fun k=>test I δ (lo+k))
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    chunks.foldl jump init=done →
    (∀i : ℕ, i<chunks.length →
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init)) →
    False := by
  intro ab check step raw jump lastStack tests
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have reach (rows : List (ℕ×List ℕ)) (finish : List (ℕ×Finset ℕ)) (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some finish) : ∃z∈finish,possible z := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some finish at cert
      have eq := Option.some.inj cert
      exact eq ▸ todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                have basele : δ*(∏r∈I,r)≤B+1 := by
                  have m := Nat.mul_le_mul_right (δ*(∏r∈I,r)) (Nat.one_le_two_pow (n:=j))
                  dsimp only [q] at qB
                  rw [mul_assoc] at qB
                  omega
                let base := δ*(∏r∈I,r)
                have pos : 0<base := by
                  by_contra! nz
                  have z : base=0 := by omega
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc,show δ*(∏r∈I,r)=0 from z,mul_zero] at bq
                  omega
                have top : 2^j*base≤row.1+1 := by
                  change 2^j*δ*(∏r∈I,r)-1≤row.1 at qB
                  rw [mul_assoc] at qB
                  change 2^j*(δ*(∏r∈I,r))≤row.1+1; omega
                have bot : b+1≤2^j*base := by
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc] at bq
                  change b+1≤2^j*(δ*(∏r∈I,r)); omega
                have st : Nat.log 2 ((b+1)/base)≤j := by
                  rw [←Nat.log_pow (b:=2) (by decide) j]
                  apply Nat.log_mono_right
                  exact (Nat.div_le_iff_le_mul pos).mpr (by omega)
                have en : j≤Nat.log 2 ((row.1+1)/base) := Nat.le_log_of_pow_le (by decide)
                  ((Nat.le_div_iff_mul_le pos).mpr top)
                have tested := ck I hiI δ dd
                change δ*(∏r∈I,r)≤row.1+1 at basele
                rw [if_neg (not_lt_of_ge basele)] at tested
                simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tested
                by_cases hit : reject q=true
                · exact sound q hit
                · have witness : reject q=false := Bool.eq_false_iff.mpr hit
                  let lo := Nat.log 2 ((b+1)/base)
                  have add : Nat.log 2 ((b+1)/(δ*(∏r∈I,r)))+(j-lo)=j := by change lo+(j-lo)=j; omega
                  have ran : j-lo<Nat.log 2 ((row.1+1)/(δ*(∏r∈I,r)))+1-Nat.log 2 ((b+1)/(δ*(∏r∈I,r))) := by
                    change j-lo<Nat.log 2 ((row.1+1)/base)+1-lo; dsimp only [lo]; omega
                  have t := tested (j-lo) ran
                  rw [add] at t
                  exact (rest (Or.inr (t bq qB outside (fun h=>rest (Or.inl h)) (fun h=>nmem (List.mem_toFinset.mpr h)) witness))).elim)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  have finish (bs : List (List (ℕ×List ℕ))) (st : List (ℕ×Finset ℕ)) (has : ∃z∈st,possible z)
      (last : bs.foldl jump st=done) (ok : ∀i : ℕ, i<bs.length →
        (bs[i]!).foldlM step ((bs.take i).foldl jump st)=some ((bs.take (i+1)).foldl jump st)) : False := by
    induction bs generalizing st with
    | nil => change st=done at last; exact ending (last ▸ has)
    | cons chunk bs ih =>
      have first := ok 0 (by simp)
      change chunk.foldlM step st=some (jump st chunk) at first
      apply ih (jump st chunk) (reach chunk _ st has first) last
      intro i hi
      have next := ok (i+1) (by simp [hi])
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.foldl_cons] using next
  exact finish chunks init initial lastStack tests
end OMA.MultiPrimePrefix

namespace OMA.MultiPrimePrefix
open Finset
/-- A divisor strictly between one and the candidate certifies compositeness. -/
theorem divisor_reject (Wits : Finset ℕ) (q : ℕ) :
    decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)=true → ¬q.Prime := by
  intro hit
  obtain ⟨v,_,h1,h2,h3⟩:=of_decide_eq_true hit
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2

/-- Gcd against a product tests several possible prime divisors at once. -/
theorem gcd_reject (Wits : Finset ℕ) (q : ℕ) :
    decide (∃v∈Wits,1<q.gcd v ∧ q.gcd v<q)=true → ¬q.Prime := by
  intro hit
  obtain ⟨v,_,h1,h2⟩:=of_decide_eq_true hit
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) h1 h2
end OMA.MultiPrimePrefix

/- A finite certificate of obligatory ordinary primes gives a necessary valuation inequality at every odd prime. -/
namespace OMA.ResidualClosure
open Finset

theorem capacity {B V k U c : ℕ} (hc : 0<c) (bp : 0<B) (up : 0<U) (vb : B∣V)
    {S T : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣B*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    {r : ℕ} (pr : r.Prime) (nt : r≠2) :
    (B*U*(∏q∈T,(q+1))).factorization r ≤ c.factorization r + (if r∣c then 0 else 1) := by
  classical
  have sub := support hc (fun q qs=>⟨(ord q qs).1,(ord q qs).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,s⟩:=cert q qt
    exact ⟨p,n2,off,s.imp (fun d=>d.trans (Nat.mul_dvd_mul_right vb U)) id⟩)
  have dv : B*U*(∏q∈T,(q+1))∣2^k*c*(∏q∈S,q) := by
    rw [←flat,←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_right vb U) (dvd_mul_left ..)
  have pn : (∏q∈S,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q mem=>(ord q mem).1.ne_zero)
  have sn : 0<∏q∈T,(q+1) := Finset.prod_pos (fun q _=>by omega)
  have kn : (2^k:ℕ)≠0 := by positivity
  have v := ((Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos bp up) sn).ne'
    (mul_ne_zero (mul_ne_zero kn hc.ne') pn)).mpr dv) r
  have hv : (∏q∈S,q).factorization r=if r∈S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q h=>(ord q h).1.ne_zero),Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q h=>by rw [(ord q h).1.factorization,Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have nod : ¬r∣2^k := fun d=>nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  simp only [Nat.factorization_mul (mul_ne_zero kn hc.ne') pn,Nat.factorization_mul kn hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,zero_add,hv] at v
  by_cases h : r∣c
  · have out : r∉S := fun mem=>(ord r mem).2.2 h
    simpa only [if_pos h,if_neg out,add_zero] using v
  · simp only [if_neg h]
    split_ifs at v <;> omega

end OMA.ResidualClosure


/- Enumeration of odd squareful cores and fixed-source capacity obstructions. -/
namespace OMA.CapCensus
open Finset

/-- The exponents two and three generate every integer at least two. -/
theorem square_cube {c : ℕ} (hc : 0<c) (sf : ∀p∈c.primeFactors,2≤c.factorization p) :
    ∃x y : ℕ,c=x^2*y^3 := by
  let x (p : ℕ) := (c.factorization p - 3*(c.factorization p%2))/2
  let y (p : ℕ) := c.factorization p%2
  refine ⟨∏p∈c.primeFactors,p^x p,∏p∈c.primeFactors,p^y p,?_⟩
  rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      have h := sf p hp
      dsimp [x,y]
      omega

/-- The numeric portion of a valuation certificate uses only divisibility. -/
theorem exclude {c U V k : ℕ} (five : 5∣V) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (r e : ℕ) (T : Finset ℕ) (rp : r.Prime) (allp : ∀q∈T,q.Prime)
    (num : 0<c ∧ 0<U ∧ r≠2 ∧ 0<e ∧ ¬r^(e+1)∣c ∧ r^(e+1)∣5*U*(∏q∈T,(q+1)) ∧
      ∀q∈T,q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃s∈T,q<s ∧ q∣s+1)) : False := by
  rcases num with ⟨hc,hu,r2,he,rfree,need,closed⟩
  have h:=OMA.ResidualClosure.capacity hc (by decide : 0<5) hu five ord flat
    (fun q hq=>⟨allp q hq,closed q hq⟩) rp r2
  have prodpos : 0<∏q∈T,(q+1) := Finset.prod_pos (fun q _=>by omega)
  have lb := (rp.pow_dvd_iff_le_factorization (Nat.mul_pos (Nat.mul_pos (by decide) hu) prodpos).ne').mp need
  by_cases d : r∣c
  · rw [if_pos d] at h
    exact rfree ((rp.pow_dvd_iff_le_factorization hc.ne').mpr (by omega))
  · rw [if_neg d,Nat.factorization_eq_zero_of_not_dvd d] at h
    omega

end OMA.CapCensus


/- Small certificates for the demand filter. -/
namespace OMA.CapCensus
open Finset

theorem bound_x {x y n : ℕ} (bound : x^2*y^3≤1000000)
    (lim : 1000000 < (n+1)^2*y^3) : x≤n := by
  by_contra! bad
  exact (Nat.not_lt_of_ge bound) (lim.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad 2)))

end OMA.CapCensus


/- Supporting small prime certificates and the surviving core values. -/
namespace OMA.CapCensus
open Finset
theorem cp3 : Nat.Prime 3 := by norm_num1
theorem cp5 : Nat.Prime 5 := by norm_num1
theorem cp7 : Nat.Prime 7 := by norm_num1
theorem cp11 : Nat.Prime 11 := by norm_num1
theorem cp13 : Nat.Prime 13 := by norm_num1
theorem cp17 : Nat.Prime 17 := by norm_num1
theorem cp19 : Nat.Prime 19 := by norm_num1
theorem cp23 : Nat.Prime 23 := by norm_num1
theorem cp29 : Nat.Prime 29 := by norm_num1
theorem cp37 : Nat.Prime 37 := by norm_num1
theorem cp41 : Nat.Prime 41 := by norm_num1
theorem cp43 : Nat.Prime 43 := by norm_num1
theorem cp47 : Nat.Prime 47 := by norm_num1
theorem cp53 : Nat.Prime 53 := by norm_num1
theorem cp61 : Nat.Prime 61 := by norm_num1
theorem cp67 : Nat.Prime 67 := by norm_num1
theorem cp73 : Nat.Prime 73 := by norm_num1
theorem cp79 : Nat.Prime 79 := by norm_num1
theorem cp97 : Nat.Prime 97 := by norm_num1
theorem cp101 : Nat.Prime 101 := by norm_num1
theorem cp103 : Nat.Prime 103 := by norm_num1
theorem cp107 : Nat.Prime 107 := by norm_num1
theorem cp109 : Nat.Prime 109 := by norm_num1
theorem cp113 : Nat.Prime 113 := by norm_num1
theorem cp131 : Nat.Prime 131 := by norm_num1
theorem cp137 : Nat.Prime 137 := by norm_num1
theorem cp139 : Nat.Prime 139 := by norm_num1
theorem cp149 : Nat.Prime 149 := by norm_num1
theorem cp151 : Nat.Prime 151 := by norm_num1
theorem cp157 : Nat.Prime 157 := by norm_num1
theorem cp173 : Nat.Prime 173 := by norm_num1
theorem cp181 : Nat.Prime 181 := by norm_num1
theorem cp191 : Nat.Prime 191 := by norm_num1
theorem cp193 : Nat.Prime 193 := by norm_num1
theorem cp197 : Nat.Prime 197 := by norm_num1
theorem cp211 : Nat.Prime 211 := by norm_num1
theorem cp223 : Nat.Prime 223 := by norm_num1
theorem cp229 : Nat.Prime 229 := by norm_num1
theorem cp233 : Nat.Prime 233 := by norm_num1
theorem cp241 : Nat.Prime 241 := by norm_num1
theorem cp257 : Nat.Prime 257 := by norm_num1
theorem cp269 : Nat.Prime 269 := by norm_num1
theorem cp277 : Nat.Prime 277 := by norm_num1
theorem cp281 : Nat.Prime 281 := by norm_num1
theorem cp293 : Nat.Prime 293 := by norm_num1
theorem cp307 : Nat.Prime 307 := by norm_num1
theorem cp313 : Nat.Prime 313 := by norm_num1
theorem cp349 : Nat.Prime 349 := by norm_num1
theorem cp353 : Nat.Prime 353 := by norm_num1
theorem cp373 : Nat.Prime 373 := by norm_num1
theorem cp383 : Nat.Prime 383 := by norm_num1
theorem cp401 : Nat.Prime 401 := by norm_num1
theorem cp421 : Nat.Prime 421 := by norm_num1
theorem cp433 : Nat.Prime 433 := by norm_num1
theorem cp439 : Nat.Prime 439 := by norm_num1
theorem cp443 : Nat.Prime 443 := by norm_num1
theorem cp449 : Nat.Prime 449 := by norm_num1
theorem cp457 : Nat.Prime 457 := by norm_num1
theorem cp461 : Nat.Prime 461 := by norm_num1
theorem cp521 : Nat.Prime 521 := by norm_num1
theorem cp523 : Nat.Prime 523 := by norm_num1
theorem cp557 : Nat.Prime 557 := by norm_num1
theorem cp577 : Nat.Prime 577 := by norm_num1
theorem cp593 : Nat.Prime 593 := by norm_num1
theorem cp601 : Nat.Prime 601 := by norm_num1
theorem cp613 : Nat.Prime 613 := by norm_num1
theorem cp617 : Nat.Prime 617 := by norm_num1
theorem cp619 : Nat.Prime 619 := by norm_num1
theorem cp647 : Nat.Prime 647 := by norm_num1
theorem cp653 : Nat.Prime 653 := by norm_num1
theorem cp739 : Nat.Prime 739 := by norm_num1
theorem cp809 : Nat.Prime 809 := by norm_num1
theorem cp859 : Nat.Prime 859 := by norm_num1
theorem cp877 : Nat.Prime 877 := by norm_num1
theorem cp911 : Nat.Prime 911 := by norm_num1
theorem cp941 : Nat.Prime 941 := by norm_num1
theorem cp1009 : Nat.Prime 1009 := by norm_num1
theorem cp1061 : Nat.Prime 1061 := by norm_num1
theorem cp1129 : Nat.Prime 1129 := by norm_num1
theorem cp1171 : Nat.Prime 1171 := by norm_num1
theorem cp1201 : Nat.Prime 1201 := by norm_num1
theorem cp1237 : Nat.Prime 1237 := by norm_num1
theorem cp1259 : Nat.Prime 1259 := by norm_num1
theorem cp1277 : Nat.Prime 1277 := by norm_num1
theorem cp1289 : Nat.Prime 1289 := by norm_num1
theorem cp1429 : Nat.Prime 1429 := by norm_num1
theorem cp1609 : Nat.Prime 1609 := by norm_num1
theorem cp1613 : Nat.Prime 1613 := by norm_num1
theorem cp1627 : Nat.Prime 1627 := by norm_num1
theorem cp1741 : Nat.Prime 1741 := by norm_num1
theorem cp1861 : Nat.Prime 1861 := by norm_num1
theorem cp1877 : Nat.Prime 1877 := by norm_num1
theorem cp1889 : Nat.Prime 1889 := by norm_num1
theorem cp2017 : Nat.Prime 2017 := by norm_num1
theorem cp2141 : Nat.Prime 2141 := by norm_num1
theorem cp2203 : Nat.Prime 2203 := by norm_num1
theorem cp2371 : Nat.Prime 2371 := by norm_num1
theorem cp2393 : Nat.Prime 2393 := by norm_num1
theorem cp2411 : Nat.Prime 2411 := by norm_num1
theorem cp2521 : Nat.Prime 2521 := by norm_num1
theorem cp2551 : Nat.Prime 2551 := by norm_num1
theorem cp2609 : Nat.Prime 2609 := by norm_num1
theorem cp2657 : Nat.Prime 2657 := by norm_num1
theorem cp2693 : Nat.Prime 2693 := by norm_num1
theorem cp2789 : Nat.Prime 2789 := by norm_num1
theorem cp3037 : Nat.Prime 3037 := by norm_num1
theorem cp3121 : Nat.Prime 3121 := by norm_num1
theorem cp3181 : Nat.Prime 3181 := by norm_num1
theorem cp3217 : Nat.Prime 3217 := by norm_num1
theorem cp3229 : Nat.Prime 3229 := by norm_num1
theorem cp3833 : Nat.Prime 3833 := by norm_num1
theorem cp3877 : Nat.Prime 3877 := by norm_num1
theorem cp3881 : Nat.Prime 3881 := by norm_num1
theorem cp4423 : Nat.Prime 4423 := by norm_num1
theorem cp4831 : Nat.Prime 4831 := by norm_num1
theorem cp4877 : Nat.Prime 4877 := by norm_num1
theorem cp4951 : Nat.Prime 4951 := by norm_num1
theorem cp4957 : Nat.Prime 4957 := by norm_num1
theorem cp5101 : Nat.Prime 5101 := by norm_num1
theorem cp5749 : Nat.Prime 5749 := by norm_num1
theorem cp6481 : Nat.Prime 6481 := by norm_num1
theorem cp6793 : Nat.Prime 6793 := by norm_num1
theorem cp7321 : Nat.Prime 7321 := by norm_num1
theorem cp7369 : Nat.Prime 7369 := by norm_num1
theorem cp8581 : Nat.Prime 8581 := by norm_num1
theorem cp9661 : Nat.Prime 9661 := by norm_num1
theorem cp9901 : Nat.Prime 9901 := by norm_num1
theorem cp11257 : Nat.Prime 11257 := by norm_num1
theorem cp11489 : Nat.Prime 11489 := by norm_num1
theorem cp13421 : Nat.Prime 13421 := by norm_num1
theorem cp14281 : Nat.Prime 14281 := by norm_num1
theorem cp14737 : Nat.Prime 14737 := by norm_num1
theorem cp17029 : Nat.Prime 17029 := by norm_num1
theorem cp17033 : Nat.Prime 17033 := by norm_num1
theorem cp19801 : Nat.Prime 19801 := by norm_num1
theorem cp20143 : Nat.Prime 20143 := by norm_num1
theorem cp34057 : Nat.Prime 34057 := by norm_num1
theorem cp35911 : Nat.Prime 35911 := by norm_num1
theorem cp36721 : Nat.Prime 36721 := by norm_num1
theorem cp41761 : Nat.Prime 41761 := by norm_num1
theorem cp60901 : Nat.Prime 60901 := by norm_num1
theorem cp61381 : Nat.Prime 61381 := by norm_num1
theorem cp71821 : Nat.Prime 71821 := by norm_num1
theorem cp83641 : Nat.Prime 83641 := by norm_num1
theorem cp100801 : Nat.Prime 100801 := by norm_num1
theorem cp106261 : Nat.Prime 106261 := by norm_num1
theorem cp122761 : Nat.Prime 122761 := by norm_num1
theorem cp135721 : Nat.Prime 135721 := by norm_num1
theorem cp136531 : Nat.Prime 136531 := by norm_num1
theorem cp139921 : Nat.Prime 139921 := by norm_num1
theorem cp161881 : Nat.Prime 161881 := by norm_num1
theorem cp163021 : Nat.Prime 163021 := by norm_num1
theorem cp199081 : Nat.Prime 199081 := by norm_num1
theorem cp205441 : Nat.Prime 205441 := by norm_num1
theorem cp218461 : Nat.Prime 218461 := by norm_num1
theorem cp245521 : Nat.Prime 245521 := by norm_num1
theorem cp273061 : Nat.Prime 273061 := by norm_num1
theorem cp282001 : Nat.Prime 282001 := by norm_num1
theorem cp337021 : Nat.Prime 337021 := by norm_num1
theorem cp353641 : Nat.Prime 353641 := by norm_num1
theorem cp388081 : Nat.Prime 388081 := by norm_num1
theorem cp431521 : Nat.Prime 431521 := by norm_num1
theorem cp491041 : Nat.Prime 491041 := by norm_num1
end OMA.CapCensus


namespace OMA.CapTable
open Finset
private theorem prime_in (K : List ℕ) (hp : K.foldr (fun q p=>q.Prime∧p) True) :
    ∀q∈K,q.Prime := by
  induction K with
  | nil => simp
  | cons a K ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact hp.1
    · exact ih hp.2 q m

/-- One finite window. A row records a core, a prime, its available exponent,
and a set of forced ordinary primes whose shifts exceed that exponent. -/
theorem window {P : ℕ→Prop} {j y i V k : ℕ} {S : Finset ℕ}
    (N K : List ℕ) (rows : List (ℕ×ℕ×ℕ×List ℕ)) (len : ℕ)
    (ok : ∀n∈N,P n) (hp : K.foldr (fun q h=>q.Prime ∧ h) True)
    (cover : (List.range len).all (fun t=>let c:=(2*(j+t)+1)^2*y^3
      decide (c∈N ∨ ∃row∈rows,row.1=c))=true)
    (validate : rows.all (fun x=>let c:=x.1; let r:=x.2.1; let e:=x.2.2.1; let T:=x.2.2.2.toFinset
      let u:=∏p∈c.primeFactors,(1+p^c.factorization p)
      decide (r∈K ∧ 0<c ∧ 0<u ∧ r≠2 ∧ 0<e ∧ ¬r^(e+1)∣c ∧ r^(e+1)∣5*u*(∏q∈T,(q+1)) ∧
        ∀q∈T,q∈K ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*u ∨ ∃s∈T,q<s ∧ q∣s+1)))=true)
    (lo : j ≤ i) (hi : i<j+len) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*y^3))
    (flat : V*(∏p∈((2*i+1)^2*y^3).primeFactors,(1+p^((2*i+1)^2*y^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*y^3)*(∏q∈S,q)) : P ((2*i+1)^2*y^3) := by
  have m := of_decide_eq_true (List.all_eq_true.mp cover (i-j) (List.mem_range.mpr (by omega)))
  try dsimp only at m
  rw [Nat.add_sub_of_le lo] at m
  rcases m with pos|⟨⟨c,r,e,L⟩,mem,eq⟩
  · exact ok _ pos
  change c=(2*i+1)^2*y^3 at eq
  subst c
  have cert := of_decide_eq_true (List.all_eq_true.mp validate _ mem)
  try dsimp only at cert
  obtain ⟨rk,hc,hu,r2,he,free,dvd,cl⟩:=cert
  exact (OMA.CapCensus.exclude five ord flat r e L.toFinset (prime_in K hp r rk)
    (fun q h=>prime_in K hp q (cl q h).1) ⟨hc,hu,r2,he,free,dvd,fun q h=>(cl q h).2⟩).elim

end OMA.CapTable

namespace OMA.CapTable
open Finset OMA.CapCensus

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y1 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*1^3)≤1000000) (ok : ∀n∈([1,25,81,121,225,625,3025,5625,9801,27225,30625,32761,50625,60025,75625,180625,194481,290521,342225,455625,483025,540225,600625,680625,765625,819025,950625,990025] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈((2*i+1)^2*1^3).primeFactors,(1+p^((2*i+1)^2*1^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*1^3)*(∏q∈S,q)) : P ((2*i+1)^2*1^3) := by
  have limit := bound_x (n:=1000) cap (by decide +kernel)
  by_cases b20 : i<20
  · exact window (P:=P) (j:=0) (y:=1) _ [3,5,7,13,19,37,53,181,211,421]
      [(9,5,1,[]),(49,5,1,[]),(169,5,1,[]),(289,5,1,[]),(361,7,1,[13,181]),(441,5,1,[]),(529,5,1,[]),(729,5,1,[]),(841,3,1,[53,211,421]),(961,5,1,[19,37]),(1089,5,1,[]),(1225,5,2,[]),(1369,5,1,[]),(1521,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp19,cp37,cp53,cp181,cp211,cp421,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b40 : i<40
  · exact window (P:=P) (j:=20) (y:=1) _ [3,5,7,11,13,17,29,41,43,67,97,223,601,1201,1741,1861,2521,3121]
      [(1681,29,1,[]),(1849,5,1,[]),(2025,7,1,[13,41]),(2209,5,1,[]),(2401,3,1,[5,11,43,601,1201]),(2601,5,1,[]),(2809,5,1,[]),(3249,5,1,[]),(3481,3,1,[17,67,1741]),(3721,7,1,[1861]),(3969,5,1,[]),(4225,3,1,[17]),(4489,5,1,[]),(4761,5,1,[]),(5041,7,1,[97,2521]),(5329,5,1,[]),(5929,5,1,[]),(6241,7,1,[223,3121])] 20 ok ⟨cp3,cp5,cp7,cp11,cp13,cp17,cp29,cp41,cp43,cp67,cp97,cp223,cp601,cp1201,cp1741,cp1861,cp2521,cp3121,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b60 : i<60
  · exact window (P:=P) (j:=40) (y:=1) _ [3,5,7,13,29,53,97,181,193,229,233,457,2551,5101]
      [(6561,7,1,[97,193]),(6889,5,1,[]),(7225,5,2,[29]),(7569,5,1,[]),(7921,3,1,[233]),(8281,5,1,[]),(8649,5,1,[]),(9025,13,1,[181]),(9409,5,1,[]),(10201,5,1,[29,2551,5101]),(10609,5,1,[]),(11025,5,2,[]),(11449,5,1,[]),(11881,5,1,[229,457]),(12321,5,1,[]),(12769,5,1,[]),(13225,3,1,[53]),(13689,5,1,[]),(14161,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp29,cp53,cp97,cp181,cp193,cp229,cp233,cp457,cp2551,cp5101,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b80 : i<80
  · exact window (P:=P) (j:=60) (y:=1) _ [3,5,7,13,19,37,53,73,109,131,151,211,307,421,439,523,601,613,653,877,4831,7321,8581,9661]
      [(14641,3,1,[5,131,523,7321]),(15129,5,1,[]),(15625,7,1,[13,601]),(16129,5,1,[]),(16641,5,1,[]),(17161,7,1,[307,613,8581]),(17689,5,1,[]),(18225,5,2,[19,37,73]),(18769,5,1,[]),(19321,5,1,[19,151,4831,9661]),(19881,5,1,[]),(20449,5,1,[]),(21025,3,1,[53,211,421]),(21609,5,1,[]),(22201,5,1,[109,653]),(22801,5,1,[439,877]),(23409,5,1,[]),(24025,13,1,[]),(24649,5,1,[]),(25281,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp19,cp37,cp53,cp73,cp109,cp131,cp151,cp211,cp307,cp421,cp439,cp523,cp601,cp613,cp653,cp877,cp4831,cp7321,cp8581,cp9661,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b100 : i<100
  · exact window (P:=P) (j:=80) (y:=1) _ [3,5,7,19,23,29,37,41,97,137,181,193,619,4951,9901,14281,19801]
      [(25921,5,1,[]),(26569,5,1,[]),(27889,5,1,[]),(28561,7,1,[97,193,14281]),(29241,7,1,[41,181]),(29929,5,1,[]),(31329,5,1,[]),(32041,5,1,[19,37]),(33489,5,1,[]),(34225,3,1,[23,137]),(34969,5,1,[]),(35721,5,1,[]),(36481,5,1,[29]),(37249,5,1,[]),(38025,5,2,[]),(38809,5,1,[]),(39601,5,1,[619,4951,9901,19801])] 20 ok ⟨cp3,cp5,cp7,cp19,cp23,cp29,cp37,cp41,cp97,cp137,cp181,cp193,cp619,cp4951,cp9901,cp14281,cp19801,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b120 : i<120
  · exact window (P:=P) (j:=100) (y:=1) _ [3,5,7,13,29,181,197,1009,2017]
      [(40401,5,1,[]),(41209,5,1,[]),(42025,29,1,[]),(42849,5,1,[]),(43681,7,1,[13,181]),(44521,3,1,[197]),(45369,5,1,[]),(46225,5,2,[]),(47089,5,1,[]),(47961,5,1,[]),(48841,5,1,[]),(49729,5,1,[]),(51529,5,1,[]),(52441,5,1,[1009,2017]),(53361,5,1,[]),(54289,5,1,[]),(55225,13,1,[]),(56169,5,1,[]),(57121,13,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp29,cp181,cp197,cp1009,cp2017,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b140 : i<140
  · exact window (P:=P) (j:=120) (y:=1) _ [3,5,7,11,17,19,37,41,43,47,53,97,113,211,257,281,421,36721]
      [(58081,3,1,[113,257]),(59049,5,1,[]),(61009,5,1,[]),(62001,5,1,[]),(63001,17,1,[]),(64009,5,1,[]),(65025,5,2,[]),(66049,5,1,[]),(67081,5,1,[]),(68121,3,4,[5,41,53,211,421]),(69169,5,1,[]),(70225,3,1,[47,281]),(71289,5,1,[]),(72361,7,1,[97]),(73441,3,1,[5,11,43,36721]),(74529,5,1,[]),(76729,5,1,[]),(77841,5,1,[19,37])] 20 ok ⟨cp3,cp5,cp7,cp11,cp17,cp19,cp37,cp41,cp43,cp47,cp53,cp97,cp113,cp211,cp257,cp281,cp421,cp36721,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b160 : i<160
  · exact window (P:=P) (j:=140) (y:=1) _ [3,5,7,13,53,79,137,157,181,211,353,421,1741,1861,3037,41761]
      [(78961,7,1,[3037]),(80089,5,1,[]),(81225,13,1,[181]),(82369,5,1,[]),(83521,5,1,[79,157,41761]),(84681,5,1,[]),(85849,5,1,[]),(87025,13,1,[1741]),(88209,5,1,[]),(89401,5,1,[]),(90601,5,1,[]),(91809,5,1,[]),(93025,7,1,[1861]),(94249,5,1,[]),(95481,5,1,[]),(96721,3,1,[137,353]),(97969,5,1,[]),(99225,5,2,[]),(100489,5,1,[]),(101761,3,1,[53,211,421])] 20 ok ⟨cp3,cp5,cp7,cp13,cp53,cp79,cp137,cp157,cp181,cp211,cp353,cp421,cp1741,cp1861,cp3037,cp41761,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b180 : i<180
  · exact window (P:=P) (j:=160) (y:=1) _ [3,5,13,17,19,37,449,1889,2521,4957,60901]
      [(103041,5,1,[]),(104329,5,1,[]),(105625,3,1,[17]),(106929,5,1,[]),(108241,5,1,[]),(109561,3,1,[1889]),(110889,5,1,[]),(112225,3,1,[449]),(113569,5,1,[]),(114921,5,1,[]),(116281,5,1,[19,37]),(117649,5,1,[]),(119025,5,2,[]),(120409,5,1,[]),(121801,5,1,[19,37,60901]),(123201,5,1,[]),(124609,5,1,[]),(126025,13,1,[2521]),(127449,5,1,[]),(128881,5,1,[19,37,4957])] 20 ok ⟨cp3,cp5,cp13,cp17,cp19,cp37,cp449,cp1889,cp2521,cp4957,cp60901,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b200 : i<200
  · exact window (P:=P) (j:=180) (y:=1) _ [3,5,7,13,29,67,223,601,2609,3121,3833,35911,71821]
      [(130321,3,1,[3833]),(131769,5,1,[]),(133225,13,1,[]),(134689,5,1,[]),(136161,29,1,[]),(137641,5,1,[]),(139129,5,1,[]),(140625,7,1,[13,601]),(142129,5,1,[]),(143641,67,1,[35911,71821]),(145161,5,1,[]),(146689,5,1,[]),(148225,5,2,[]),(149769,5,1,[]),(151321,3,1,[2609]),(152881,5,1,[]),(154449,5,1,[]),(156025,7,1,[223,3121]),(157609,5,1,[]),(159201,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp29,cp67,cp223,cp601,cp2609,cp3121,cp3833,cp35911,cp71821,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b220 : i<220
  · exact window (P:=P) (j:=200) (y:=1) _ [3,5,7,13,17,53,67,97,193,211,293,401,421,557,1609,2141,3217,83641]
      [(160801,3,1,[53]),(162409,5,1,[]),(164025,7,1,[97,193]),(165649,5,1,[]),(167281,5,1,[1609,3217,83641]),(168921,5,1,[]),(170569,5,1,[]),(172225,13,1,[]),(173889,5,1,[]),(175561,3,1,[2141]),(177241,17,1,[67,401]),(178929,5,1,[]),(182329,5,1,[]),(184041,5,1,[]),(185761,7,1,[293]),(187489,5,1,[]),(189225,3,2,[53,211,421]),(190969,5,1,[]),(192721,3,1,[557])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp53,cp67,cp97,cp193,cp211,cp293,cp401,cp421,cp557,cp1609,cp2141,cp3217,cp83641,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b240 : i<240
  · exact window (P:=P) (j:=220) (y:=1) _ [3,5,7,13,17,29,67,139,181,233,277,1289,3877,100801,106261]
      [(196249,5,1,[]),(198025,3,1,[233]),(199809,5,1,[]),(201601,5,1,[139,277,3877,100801]),(203401,29,1,[]),(205209,5,1,[]),(207025,5,2,[]),(208849,5,1,[]),(210681,5,1,[]),(212521,3,1,[17,67,106261]),(214369,5,1,[]),(216225,13,1,[]),(218089,5,1,[]),(219961,5,1,[]),(221841,5,1,[]),(223729,5,1,[]),(225625,7,1,[13,181]),(227529,5,1,[]),(229441,5,1,[1289])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp29,cp67,cp139,cp181,cp233,cp277,cp1289,cp3877,cp100801,cp106261,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b260 : i<260
  · exact window (P:=P) (j:=240) (y:=1) _ [3,5,7,11,13,29,41,79,157,281,461,809,941,1061,2551,5101]
      [(231361,5,1,[]),(233289,5,1,[]),(235225,5,2,[79,157,941]),(237169,5,1,[]),(239121,5,1,[]),(241081,3,1,[809]),(243049,5,1,[]),(245025,7,1,[13,41]),(247009,5,1,[]),(249001,5,1,[79,157]),(251001,5,1,[]),(253009,5,1,[]),(255025,3,1,[11,29,2551,5101]),(257049,5,1,[]),(259081,3,1,[281,461]),(261121,5,1,[]),(263169,5,1,[]),(265225,3,1,[1061]),(267289,5,1,[]),(269361,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp11,cp13,cp29,cp41,cp79,cp157,cp281,cp461,cp809,cp941,cp1061,cp2551,cp5101,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b280 : i<280
  · exact window (P:=P) (j:=260) (y:=1) _ [3,5,7,11,13,41,43,53,79,157,211,313,421,859,1627,1741,1861,11257,135721,139921]
      [(271441,5,1,[859,135721]),(273529,5,1,[]),(275625,5,4,[79,157,313]),(277729,5,1,[]),(279841,11,1,[43,1627,139921]),(281961,7,1,[13,41,1741]),(284089,5,1,[]),(286225,5,2,[]),(288369,5,1,[]),(292681,13,1,[11257]),(294849,5,1,[]),(297025,13,1,[]),(299209,5,1,[]),(301401,7,1,[1861]),(303601,3,1,[53,211,421]),(305809,5,1,[]),(308025,5,2,[]),(310249,5,1,[]),(312481,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp11,cp13,cp41,cp43,cp53,cp79,cp157,cp211,cp313,cp421,cp859,cp1627,cp1741,cp1861,cp11257,cp135721,cp139921,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b300 : i<300
  · exact window (P:=P) (j:=280) (y:=1) _ [3,5,13,17,19,29,37,53,173,181,373,1277,2203,161881,163021]
      [(314721,5,1,[]),(316969,5,1,[]),(319225,3,1,[1277]),(321489,5,1,[]),(323761,3,1,[17,373,161881]),(326041,19,1,[37,2203,163021]),(328329,5,1,[]),(330625,3,1,[53]),(332929,5,1,[]),(335241,5,1,[]),(337561,5,1,[]),(339889,5,1,[]),(344569,5,1,[]),(346921,13,1,[181]),(349281,5,1,[]),(351649,5,1,[]),(354025,5,2,[]),(356409,5,1,[]),(358801,3,1,[29,173])] 20 ok ⟨cp3,cp5,cp13,cp17,cp19,cp29,cp37,cp53,cp173,cp181,cp373,cp1277,cp2203,cp161881,cp163021,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b320 : i<320
  · exact window (P:=P) (j:=300) (y:=1) _ [3,5,7,13,17,29,97,269,383,577,1613,2521,7321,7369,11489,14737,199081]
      [(361201,17,1,[577]),(363609,5,1,[]),(366025,7,1,[13,7321]),(368449,5,1,[]),(370881,5,1,[]),(373321,5,1,[]),(375769,5,1,[]),(378225,29,1,[]),(380689,5,1,[]),(383161,5,1,[7369,14737]),(385641,5,1,[]),(388129,5,1,[]),(390625,3,1,[383,11489]),(393129,5,1,[]),(395641,5,1,[]),(398161,13,1,[199081]),(400689,5,1,[]),(403225,3,1,[269,1613]),(405769,5,1,[]),(408321,7,1,[97,2521])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp29,cp97,cp269,cp383,cp577,cp1613,cp2521,cp7321,cp7369,cp11489,cp14737,cp199081,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b340 : i<340
  · exact window (P:=P) (j:=320) (y:=1) _ [3,5,7,11,17,67,241,307,613,739,1741,1861,5749,8581,205441,218461]
      [(410881,5,1,[739,205441]),(413449,5,1,[]),(416025,5,2,[]),(418609,5,1,[]),(421201,3,1,[17,67,1741]),(423801,5,1,[]),(426409,5,1,[]),(429025,7,1,[307,613,8581]),(431649,5,1,[]),(434281,11,1,[241]),(436921,5,1,[5749,218461]),(439569,5,1,[]),(442225,5,2,[]),(444889,5,1,[]),(447561,5,1,[]),(450241,7,1,[1861]),(452929,5,1,[]),(458329,5,1,[]),(461041,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp11,cp17,cp67,cp241,cp307,cp613,cp739,cp1741,cp1861,cp5749,cp8581,cp205441,cp218461,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b360 : i<360
  · exact window (P:=P) (j:=340) (y:=1) _ [3,5,7,17,79,149,157,223,313,619,1237,1877,3121,4877,6793]
      [(463761,5,1,[]),(466489,5,1,[]),(469225,5,2,[79,157,313,1877]),(471969,5,1,[]),(474721,5,1,[]),(477481,5,1,[619,1237]),(480249,5,1,[]),(485809,5,1,[]),(488601,5,1,[]),(491401,5,1,[149]),(494209,5,1,[]),(497025,5,2,[]),(499849,5,1,[]),(502681,5,1,[79,6793]),(505521,7,1,[223,3121]),(508369,5,1,[]),(511225,3,1,[17]),(514089,5,1,[]),(516961,3,1,[4877])] 20 ok ⟨cp3,cp5,cp7,cp17,cp79,cp149,cp157,cp223,cp313,cp619,cp1237,cp1877,cp3121,cp4877,cp6793,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b380 : i<380
  · exact window (P:=P) (j:=360) (y:=1) _ [3,5,7,13,17,41,53,107,211,421,1259,6481,20143,136531,273061,282001]
      [(519841,5,1,[]),(522729,5,1,[]),(525625,3,1,[53,211,421]),(528529,5,1,[]),(531441,7,1,[41,6481]),(534361,5,1,[]),(537289,5,1,[]),(543169,5,1,[]),(546121,3,1,[107,136531,273061]),(549081,5,1,[]),(552049,5,1,[]),(555025,3,1,[17]),(558009,5,1,[]),(561001,5,1,[]),(564001,3,1,[1259,20143,282001]),(567009,5,1,[]),(570025,13,1,[]),(573049,5,1,[]),(576081,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp41,cp53,cp107,cp211,cp421,cp1259,cp6481,cp20143,cp136531,cp273061,cp282001,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b400 : i<400
  · exact window (P:=P) (j:=380) (y:=1) _ [3,5,7,17,29,97,2521,17033]
      [(579121,17,1,[17033]),(582169,5,1,[]),(585225,5,2,[29]),(588289,5,1,[]),(591361,3,1,[17]),(594441,5,1,[]),(597529,5,1,[]),(603729,5,1,[]),(606841,29,1,[]),(609961,7,1,[97,2521]),(613089,5,1,[]),(616225,5,2,[]),(619369,5,1,[]),(622521,5,1,[]),(625681,5,1,[]),(628849,5,1,[]),(632025,5,2,[]),(635209,5,1,[]),(638401,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp17,cp29,cp97,cp2521,cp17033,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b420 : i<420
  · exact window (P:=P) (j:=400) (y:=1) _ [3,5,7,13,17,41,103,233,443,617,1429,2657,2789,3229,337021]
      [(641601,3,4,[17,41,233]),(644809,5,1,[]),(648025,5,2,[]),(651249,5,1,[]),(654481,5,1,[1429]),(657721,13,1,[103,617]),(660969,5,1,[]),(664225,3,1,[443,2657]),(667489,5,1,[]),(670761,5,1,[]),(674041,7,1,[337021]),(677329,5,1,[]),(683929,5,1,[]),(687241,17,1,[]),(690561,5,1,[]),(693889,5,1,[]),(697225,3,1,[2789]),(700569,5,1,[]),(703921,5,1,[3229])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp41,cp103,cp233,cp443,cp617,cp1429,cp2657,cp2789,cp3229,cp337021,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b440 : i<440
  · exact window (P:=P) (j:=420) (y:=1) _ [3,5,7,13,19,37,73,97,181,193,223,293,449,1171,2693,3121,14281,353641]
      [(707281,7,1,[293,1171,353641]),(710649,5,1,[]),(714025,7,1,[97,193,14281]),(717409,5,1,[]),(720801,5,1,[]),(724201,5,1,[]),(727609,5,1,[]),(731025,13,1,[181]),(734449,5,1,[]),(737881,3,1,[449,2693]),(741321,5,1,[]),(744769,5,1,[]),(748225,5,2,[19,37,73]),(751689,5,1,[]),(755161,7,1,[223,3121]),(758641,5,1,[]),(762129,5,1,[]),(769129,5,1,[]),(772641,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp19,cp37,cp73,cp97,cp181,cp193,cp223,cp293,cp449,cp1171,cp2693,cp3121,cp14281,cp353641,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b460 : i<460
  · exact window (P:=P) (j:=440) (y:=1) _ [3,5,7,13,19,29,37,53,97,101,113,193,211,349,421,433,1741,1861,2551,3181,5101,388081]
      [(776161,5,1,[19,37,3181,388081]),(779689,5,1,[]),(783225,13,1,[1741]),(786769,5,1,[]),(790321,5,1,[]),(793881,7,1,[97,193]),(797449,5,1,[]),(801025,7,1,[13,433]),(804609,5,1,[]),(808201,3,1,[53,211,421]),(811801,5,1,[]),(815409,5,1,[]),(822649,5,1,[]),(826281,5,1,[29,2551,5101]),(829921,5,1,[349]),(833569,5,1,[]),(837225,7,1,[1861]),(840889,5,1,[]),(844561,3,1,[101,113])] 20 ok ⟨cp3,cp5,cp7,cp13,cp19,cp29,cp37,cp53,cp97,cp101,cp113,cp193,cp211,cp349,cp421,cp433,cp1741,cp1861,cp2551,cp3181,cp5101,cp388081,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b480 : i<480
  · exact window (P:=P) (j:=460) (y:=1) _ [3,5,11,19,23,29,37,43,137,593,601,1201,2371,17029,34057,431521]
      [(848241,5,1,[]),(851929,5,1,[]),(855625,3,1,[23,137]),(859329,5,1,[]),(863041,3,1,[593,2371,431521]),(866761,3,1,[5,11,43,601,1201]),(870489,5,1,[]),(874225,5,2,[29]),(877969,5,1,[]),(881721,5,1,[]),(885481,5,1,[17029,34057]),(889249,5,1,[]),(893025,5,2,[]),(896809,5,1,[]),(900601,5,1,[]),(904401,5,1,[]),(908209,5,1,[]),(912025,5,2,[19,29,37]),(915849,5,1,[]),(919681,5,1,[])] 20 ok ⟨cp3,cp5,cp11,cp19,cp23,cp29,cp37,cp43,cp137,cp593,cp601,cp1201,cp2371,cp17029,cp34057,cp431521,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  exact window (P:=P) (j:=480) (y:=1) _ [3,5,109,229,233,457,647,653,1129,2393,3881,61381,122761,245521,491041]
      [(923521,5,1,[1129]),(927369,5,1,[]),(931225,5,2,[]),(935089,5,1,[]),(938961,5,1,[]),(942841,3,1,[2393]),(946729,5,1,[]),(954529,5,1,[]),(958441,3,1,[233]),(962361,5,1,[229,457]),(966289,5,1,[]),(970225,3,1,[647,3881]),(974169,5,1,[]),(978121,5,1,[]),(982081,5,1,[109,653,61381,122761,245521,491041]),(986049,5,1,[]),(994009,5,1,[]),(998001,5,1,[])] 20 ok ⟨cp3,cp5,cp109,cp229,cp233,cp457,cp647,cp653,cp1129,cp2393,cp3881,cp61381,cp122761,cp245521,cp491041,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y3 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*3^3)≤1000000) (ok : ∀n∈([27,243,2187,3267,6075,16875,54675,64827,114075,151875,177147,204363,264627,583443,826875,845883,884547] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈((2*i+1)^2*3^3).primeFactors,(1+p^((2*i+1)^2*3^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*3^3)*(∏q∈S,q)) : P ((2*i+1)^2*3^3) := by
  have limit := bound_x (n:=192) cap (by decide +kernel)
  by_cases b20 : i<20
  · exact window (P:=P) (j:=0) (y:=3) _ [3,5,7,13,19,37,53,61,181,211,421]
      [(675,7,1,[13]),(1323,5,1,[]),(4563,5,1,[]),(7803,5,1,[]),(9747,7,1,[181]),(11907,5,1,[]),(14283,5,1,[]),(19683,19,1,[37]),(22707,3,3,[5,53,211,421]),(25947,5,1,[19,37]),(29403,61,1,[]),(33075,5,2,[]),(36963,5,1,[]),(41067,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp19,cp37,cp53,cp61,cp181,cp211,cp421,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b40 : i<40
  · exact window (P:=P) (j:=20) (y:=3) _ [5,7,13,29,97,181,1741,1861,2521,3121]
      [(45387,29,1,[]),(49923,5,1,[]),(59643,5,1,[]),(70227,5,1,[]),(75843,5,1,[]),(81675,7,1,[13]),(87723,7,1,[13,181]),(93987,7,1,[13,1741]),(100467,7,1,[1861]),(107163,5,1,[]),(121203,5,1,[]),(128547,5,1,[]),(136107,7,1,[97,2521]),(143883,5,1,[]),(160083,5,1,[]),(168507,7,1,[3121])] 20 ok ⟨cp5,cp7,cp13,cp29,cp97,cp181,cp1741,cp1861,cp2521,cp3121,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b60 : i<60
  · exact window (P:=P) (j:=40) (y:=3) _ [3,5,7,13,17,19,29,37,181,229,233,457,2551,5101]
      [(186003,5,1,[]),(195075,5,2,[29]),(213867,3,3,[17,233]),(223587,5,1,[]),(233523,5,1,[19,37]),(243675,7,1,[181]),(254043,5,1,[]),(275427,5,1,[29,2551,5101]),(286443,5,1,[]),(297675,5,2,[]),(309123,5,1,[]),(320787,5,1,[229,457]),(332667,5,1,[]),(344763,5,1,[]),(357075,7,1,[13]),(369603,5,1,[]),(382347,5,1,[])] 20 ok ⟨cp3,cp5,cp7,cp13,cp17,cp19,cp29,cp37,cp181,cp229,cp233,cp457,cp2551,cp5101,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b80 : i<80
  · exact window (P:=P) (j:=60) (y:=3) _ [5,7,13,19,29,37,109,151,439,601,653,877,4831,7321,8581,9661]
      [(395307,7,1,[7321]),(408483,29,1,[]),(421875,7,1,[601]),(435483,5,1,[]),(449307,5,1,[]),(463347,7,1,[8581]),(477603,5,1,[]),(492075,19,1,[37]),(506763,5,1,[]),(521667,5,1,[19,151,4831,9661]),(536787,5,1,[]),(552123,5,1,[]),(567675,7,1,[13]),(599427,5,1,[109,653]),(615627,5,1,[439,877]),(632043,5,1,[]),(648675,13,1,[]),(665523,5,1,[]),(682587,5,1,[])] 20 ok ⟨cp5,cp7,cp13,cp19,cp29,cp37,cp109,cp151,cp439,cp601,cp653,cp877,cp4831,cp7321,cp8581,cp9661,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  exact window (P:=P) (j:=80) (y:=3) _ [5,7,13,29,61,97,181,193,433,1861,14281]
      [(699867,5,1,[]),(717363,5,1,[]),(735075,61,1,[]),(753003,5,1,[]),(771147,7,1,[97,193,14281]),(789507,7,1,[13,181]),(808083,5,1,[]),(865107,7,1,[433]),(904203,7,1,[1861]),(924075,7,1,[13]),(944163,5,1,[]),(964467,5,1,[]),(984987,5,1,[29])] 16 ok ⟨cp5,cp7,cp13,cp29,cp61,cp97,cp181,cp193,cp433,cp1861,cp14281,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y5 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*5^3)≤1000000) (ok : ∀n∈([1125,91125,136125,496125] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈((2*i+1)^2*5^3).primeFactors,(1+p^((2*i+1)^2*5^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*5^3)*(∏q∈S,q)) : P ((2*i+1)^2*5^3) := by
  have limit := bound_x (n:=89) cap (by decide +kernel)
  by_cases b20 : i<20
  · exact window (P:=P) (j:=0) (y:=5) _ [3,5,7,17,41,449,521]
      [(125,3,1,[]),(3125,3,1,[521]),(6125,3,1,[]),(10125,7,1,[41]),(15125,3,1,[]),(21125,3,1,[]),(28125,3,2,[521]),(36125,3,1,[]),(45125,3,1,[]),(55125,5,3,[]),(66125,3,1,[]),(78125,3,1,[449]),(105125,3,1,[]),(120125,3,1,[]),(153125,3,1,[521]),(171125,3,1,[]),(190125,3,2,[17])] 20 ok ⟨cp3,cp5,cp7,cp17,cp41,cp449,cp521,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  by_cases b40 : i<40
  · exact window (P:=P) (j:=20) (y:=5) _ [3,7,29,41,53,181,449,521]
      [(210125,3,1,[]),(231125,3,1,[]),(253125,3,4,[29,41,521]),(276125,3,1,[]),(300125,3,1,[]),(325125,3,2,[29]),(351125,3,1,[]),(378125,3,1,[521]),(406125,7,1,[181]),(435125,3,1,[]),(465125,3,1,[]),(528125,3,1,[521]),(561125,3,1,[]),(595125,3,2,[53]),(630125,3,1,[]),(666125,3,1,[]),(703125,3,2,[449]),(741125,3,1,[]),(780125,3,1,[])] 20 ok ⟨cp3,cp7,cp29,cp41,cp53,cp181,cp449,cp521,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  exact window (P:=P) (j:=40) (y:=5) _ [3,7,53,97,193,211,421,521]
      [(820125,7,1,[97,193]),(861125,3,1,[]),(903125,3,1,[521]),(946125,3,2,[53,211,421]),(990125,3,1,[])] 5 ok ⟨cp3,cp7,cp53,cp97,cp193,cp211,cp421,cp521,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y7 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*7^3)≤1000000) (ok : ∀n∈([8575,27783,41503,77175,214375,694575] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*7^3))
    (flat : V*(∏p∈((2*i+1)^2*7^3).primeFactors,(1+p^((2*i+1)^2*7^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*7^3)*(∏q∈S,q)) : P ((2*i+1)^2*7^3) := by
  have limit := bound_x (n:=53) cap (by decide +kernel)
  by_cases b20 : i<20
  · exact window (P:=P) (j:=0) (y:=7) _ [3,5,11,19,37,43,53,191,211,421]
      [(343,3,1,[5,11,43]),(3087,5,1,[]),(16807,3,1,[11,191]),(57967,5,1,[]),(99127,5,1,[]),(123823,3,1,[5,11,43]),(151263,5,1,[]),(181447,5,1,[]),(250047,5,1,[]),(288463,3,1,[53,211,421]),(329623,5,1,[19,37]),(373527,5,1,[]),(420175,3,1,[11,191]),(469567,5,1,[]),(521703,5,1,[])] 20 ok ⟨cp3,cp5,cp11,cp19,cp37,cp43,cp53,cp191,cp211,cp421,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat
  exact window (P:=P) (j:=20) (y:=7) _ [3,5,29,113,911]
      [(576583,29,1,[]),(634207,5,1,[]),(757687,5,1,[]),(823543,3,1,[113,911]),(892143,5,1,[]),(963487,5,1,[])] 7 ok ⟨cp3,cp5,cp29,cp113,cp911,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y9 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*9^3)≤1000000) (ok : ∀n∈([455625] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*9^3))
    (flat : V*(∏p∈((2*i+1)^2*9^3).primeFactors,(1+p^((2*i+1)^2*9^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*9^3)*(∏q∈S,q)) : P ((2*i+1)^2*9^3) := by
  have limit := bound_x (n:=37) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=9) _ [5,7,19,37,41,73,97,193,6481]
      [(729,5,1,[]),(6561,7,1,[97,193]),(18225,5,2,[19,37,73]),(35721,5,1,[]),(59049,5,1,[]),(88209,5,1,[]),(123201,5,1,[]),(164025,7,1,[97,193]),(210681,5,1,[]),(263169,5,1,[]),(321489,5,1,[]),(385641,5,1,[]),(531441,7,1,[41,6481]),(613089,5,1,[]),(700569,5,1,[]),(793881,7,1,[97,193]),(893025,5,2,[]),(998001,5,1,[])] 19 ok ⟨cp5,cp7,cp19,cp37,cp41,cp73,cp97,cp193,cp6481,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y11 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*11^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*11^3))
    (flat : V*(∏p∈((2*i+1)^2*11^3).primeFactors,(1+p^((2*i+1)^2*11^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*11^3)*(∏q∈S,q)) : P ((2*i+1)^2*11^3) := by
  have limit := bound_x (n:=27) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=11) _ [3,5,19,37,13421]
      [(1331,3,1,[]),(11979,5,1,[]),(33275,3,1,[]),(65219,3,1,[]),(107811,5,1,[19,37]),(161051,3,1,[13421]),(224939,3,1,[]),(299475,5,2,[19,37]),(384659,3,1,[]),(480491,3,1,[]),(586971,5,1,[]),(704099,3,1,[]),(831875,3,1,[]),(970299,5,1,[])] 14 ok ⟨cp3,cp5,cp19,cp37,cp13421,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y13 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*13^3)≤1000000) (ok : ∀n∈([54925] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*13^3))
    (flat : V*(∏p∈((2*i+1)^2*13^3).primeFactors,(1+p^((2*i+1)^2*13^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*13^3)*(∏q∈S,q)) : P ((2*i+1)^2*13^3) := by
  have limit := bound_x (n:=21) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=13) _ [3,5,7,79,157,181,2411]
      [(2197,5,1,[79,157]),(19773,5,1,[]),(107653,5,1,[]),(177957,5,1,[79,157]),(265837,5,1,[79,157]),(371293,3,1,[2411]),(494325,5,2,[79,157]),(634933,5,1,[]),(793117,7,1,[181]),(968877,5,1,[])] 11 ok ⟨cp3,cp5,cp7,cp79,cp157,cp181,cp2411,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y15 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*15^3)≤1000000) (ok : ∀n∈([30375,165375,273375,759375] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*15^3))
    (flat : V*(∏p∈((2*i+1)^2*15^3).primeFactors,(1+p^((2*i+1)^2*15^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*15^3)*(∏q∈S,q)) : P ((2*i+1)^2*15^3) := by
  have limit := bound_x (n:=17) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=15) _ [3,7,29,521]
      [(3375,7,1,[]),(84375,3,3,[29,521]),(408375,7,1,[]),(570375,7,1,[]),(975375,7,1,[])] 9 ok ⟨cp3,cp7,cp29,cp521,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y17 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*17^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*17^3))
    (flat : V*(∏p∈((2*i+1)^2*17^3).primeFactors,(1+p^((2*i+1)^2*17^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*17^3)*(∏q∈S,q)) : P ((2*i+1)^2*17^3) := by
  have limit := bound_x (n:=14) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=17) _ [3,7,41]
      [(4913,3,1,[]),(44217,3,2,[]),(122825,3,1,[]),(240737,3,1,[]),(397953,7,1,[41]),(594473,3,1,[]),(830297,3,1,[])] 7 ok ⟨cp3,cp7,cp41,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y19 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*19^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*19^3))
    (flat : V*(∏p∈((2*i+1)^2*19^3).primeFactors,(1+p^((2*i+1)^2*19^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*19^3)*(∏q∈S,q)) : P ((2*i+1)^2*19^3) := by
  have limit := bound_x (n:=12) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=19) _ [5,7]
      [(6859,5,1,[]),(61731,5,1,[]),(171475,7,1,[]),(336091,5,1,[]),(555579,5,1,[]),(829939,5,1,[])] 6 ok ⟨cp5,cp7,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y21 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*21^3)≤1000000) (ok : ∀n∈([9261,83349,231525,453789,750141] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*21^3))
    (flat : V*(∏p∈((2*i+1)^2*21^3).primeFactors,(1+p^((2*i+1)^2*21^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*21^3)*(∏q∈S,q)) : P ((2*i+1)^2*21^3) := by
  have limit := bound_x (n:=10) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=21) _ []
      [] 5 ok trivial (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y23 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*23^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*23^3))
    (flat : V*(∏p∈((2*i+1)^2*23^3).primeFactors,(1+p^((2*i+1)^2*23^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*23^3)*(∏q∈S,q)) : P ((2*i+1)^2*23^3) := by
  have limit := bound_x (n:=9) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=23) _ [3,5,13]
      [(12167,3,1,[]),(109503,5,1,[]),(304175,3,1,[]),(596183,3,1,[]),(985527,13,1,[])] 5 ok ⟨cp3,cp5,cp13,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y25 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*25^3)≤1000000) (ok : ∀n∈([765625] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*25^3))
    (flat : V*(∏p∈((2*i+1)^2*25^3).primeFactors,(1+p^((2*i+1)^2*25^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*25^3)*(∏q∈S,q)) : P ((2*i+1)^2*25^3) := by
  have limit := bound_x (n:=8) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=25) _ [3,7,13,383,601,11489]
      [(15625,7,1,[13,601]),(140625,7,1,[13,601]),(390625,3,1,[383,11489])] 4 ok ⟨cp3,cp7,cp13,cp383,cp601,cp11489,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y27 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*27^3)≤1000000) (ok : ∀n∈([177147] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*27^3))
    (flat : V*(∏p∈((2*i+1)^2*27^3).primeFactors,(1+p^((2*i+1)^2*27^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*27^3)*(∏q∈S,q)) : P ((2*i+1)^2*27^3) := by
  have limit := bound_x (n:=7) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=27) _ [5,19,37]
      [(19683,19,1,[37]),(492075,19,1,[37]),(964467,5,1,[])] 4 ok ⟨cp5,cp19,cp37,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y29 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*29^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*29^3))
    (flat : V*(∏p∈((2*i+1)^2*29^3).primeFactors,(1+p^((2*i+1)^2*29^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*29^3)*(∏q∈S,q)) : P ((2*i+1)^2*29^3) := by
  have limit := bound_x (n:=6) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=29) _ [3,5]
      [(24389,3,1,[]),(219501,5,1,[]),(609725,3,1,[])] 3 ok ⟨cp3,cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y31 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*31^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*31^3))
    (flat : V*(∏p∈((2*i+1)^2*31^3).primeFactors,(1+p^((2*i+1)^2*31^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*31^3)*(∏q∈S,q)) : P ((2*i+1)^2*31^3) := by
  have limit := bound_x (n:=5) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=31) _ [5,7]
      [(29791,7,1,[]),(268119,5,1,[]),(744775,7,1,[])] 3 ok ⟨cp5,cp7,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y33 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*33^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*33^3))
    (flat : V*(∏p∈((2*i+1)^2*33^3).primeFactors,(1+p^((2*i+1)^2*33^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*33^3)*(∏q∈S,q)) : P ((2*i+1)^2*33^3) := by
  have limit := bound_x (n:=5) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=33) _ [5,7,13,19,37]
      [(35937,5,1,[19,37]),(323433,5,1,[19,37]),(898425,7,1,[13])] 3 ok ⟨cp5,cp7,cp13,cp19,cp37,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y35 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*35^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*35^3))
    (flat : V*(∏p∈((2*i+1)^2*35^3).primeFactors,(1+p^((2*i+1)^2*35^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*35^3)*(∏q∈S,q)) : P ((2*i+1)^2*35^3) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=35) _ [3,11,43]
      [(42875,3,1,[]),(385875,3,2,[11,43])] 2 ok ⟨cp3,cp11,cp43,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y37 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*37^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*37^3))
    (flat : V*(∏p∈((2*i+1)^2*37^3).primeFactors,(1+p^((2*i+1)^2*37^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*37^3)*(∏q∈S,q)) : P ((2*i+1)^2*37^3) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=37) _ [5,19]
      [(50653,5,1,[19]),(455877,5,1,[])] 2 ok ⟨cp5,cp19,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y39 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*39^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*39^3))
    (flat : V*(∏p∈((2*i+1)^2*39^3).primeFactors,(1+p^((2*i+1)^2*39^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*39^3)*(∏q∈S,q)) : P ((2*i+1)^2*39^3) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=39) _ [5,7,79,157]
      [(59319,7,1,[]),(533871,5,1,[79,157])] 2 ok ⟨cp5,cp7,cp79,cp157,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y41 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*41^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*41^3))
    (flat : V*(∏p∈((2*i+1)^2*41^3).primeFactors,(1+p^((2*i+1)^2*41^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*41^3)*(∏q∈S,q)) : P ((2*i+1)^2*41^3) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=41) _ [3,5]
      [(68921,3,1,[]),(620289,5,1,[])] 2 ok ⟨cp3,cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y43 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*43^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*43^3))
    (flat : V*(∏p∈((2*i+1)^2*43^3).primeFactors,(1+p^((2*i+1)^2*43^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*43^3)*(∏q∈S,q)) : P ((2*i+1)^2*43^3) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=43) _ [5,139]
      [(79507,5,1,[139]),(715563,5,1,[])] 2 ok ⟨cp5,cp139,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y45 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*45^3)≤1000000) (ok : ∀n∈([91125] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*45^3))
    (flat : V*(∏p∈((2*i+1)^2*45^3).primeFactors,(1+p^((2*i+1)^2*45^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*45^3)*(∏q∈S,q)) : P ((2*i+1)^2*45^3) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=45) _ [7,97,193]
      [(820125,7,1,[97,193])] 2 ok ⟨cp7,cp97,cp193,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y47 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*47^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*47^3))
    (flat : V*(∏p∈((2*i+1)^2*47^3).primeFactors,(1+p^((2*i+1)^2*47^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*47^3)*(∏q∈S,q)) : P ((2*i+1)^2*47^3) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=47) _ [3,5]
      [(103823,3,1,[]),(934407,5,1,[])] 2 ok ⟨cp3,cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y49 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*49^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*49^3))
    (flat : V*(∏p∈((2*i+1)^2*49^3).primeFactors,(1+p^((2*i+1)^2*49^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*49^3)*(∏q∈S,q)) : P ((2*i+1)^2*49^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=49) _ [5]
      [(117649,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y51 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*51^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*51^3))
    (flat : V*(∏p∈((2*i+1)^2*51^3).primeFactors,(1+p^((2*i+1)^2*51^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*51^3)*(∏q∈S,q)) : P ((2*i+1)^2*51^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=51) _ [7]
      [(132651,7,1,[])] 1 ok ⟨cp7,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y53 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*53^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*53^3))
    (flat : V*(∏p∈((2*i+1)^2*53^3).primeFactors,(1+p^((2*i+1)^2*53^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*53^3)*(∏q∈S,q)) : P ((2*i+1)^2*53^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=53) _ [3]
      [(148877,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y55 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*55^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*55^3))
    (flat : V*(∏p∈((2*i+1)^2*55^3).primeFactors,(1+p^((2*i+1)^2*55^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*55^3)*(∏q∈S,q)) : P ((2*i+1)^2*55^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=55) _ [3]
      [(166375,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y57 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*57^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*57^3))
    (flat : V*(∏p∈((2*i+1)^2*57^3).primeFactors,(1+p^((2*i+1)^2*57^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*57^3)*(∏q∈S,q)) : P ((2*i+1)^2*57^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=57) _ [5]
      [(185193,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y59 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*59^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*59^3))
    (flat : V*(∏p∈((2*i+1)^2*59^3).primeFactors,(1+p^((2*i+1)^2*59^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*59^3)*(∏q∈S,q)) : P ((2*i+1)^2*59^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=59) _ [3]
      [(205379,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y61 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*61^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*61^3))
    (flat : V*(∏p∈((2*i+1)^2*61^3).primeFactors,(1+p^((2*i+1)^2*61^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*61^3)*(∏q∈S,q)) : P ((2*i+1)^2*61^3) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=61) _ [3,11,131,523]
      [(226981,3,1,[11,131,523])] 1 ok ⟨cp3,cp11,cp131,cp523,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y63 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*63^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*63^3))
    (flat : V*(∏p∈((2*i+1)^2*63^3).primeFactors,(1+p^((2*i+1)^2*63^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*63^3)*(∏q∈S,q)) : P ((2*i+1)^2*63^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=63) _ [5]
      [(250047,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y65 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*65^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*65^3))
    (flat : V*(∏p∈((2*i+1)^2*65^3).primeFactors,(1+p^((2*i+1)^2*65^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*65^3)*(∏q∈S,q)) : P ((2*i+1)^2*65^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=65) _ [3]
      [(274625,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y67 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*67^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*67^3))
    (flat : V*(∏p∈((2*i+1)^2*67^3).primeFactors,(1+p^((2*i+1)^2*67^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*67^3)*(∏q∈S,q)) : P ((2*i+1)^2*67^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=67) _ [5,79,4423]
      [(300763,5,1,[79,4423])] 1 ok ⟨cp5,cp79,cp4423,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y69 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*69^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*69^3))
    (flat : V*(∏p∈((2*i+1)^2*69^3).primeFactors,(1+p^((2*i+1)^2*69^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*69^3)*(∏q∈S,q)) : P ((2*i+1)^2*69^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=69) _ [13]
      [(328509,13,1,[])] 1 ok ⟨cp13,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y71 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*71^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*71^3))
    (flat : V*(∏p∈((2*i+1)^2*71^3).primeFactors,(1+p^((2*i+1)^2*71^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*71^3)*(∏q∈S,q)) : P ((2*i+1)^2*71^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=71) _ [3]
      [(357911,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y73 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*73^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*73^3))
    (flat : V*(∏p∈((2*i+1)^2*73^3).primeFactors,(1+p^((2*i+1)^2*73^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*73^3)*(∏q∈S,q)) : P ((2*i+1)^2*73^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=73) _ [5,19,37]
      [(389017,5,1,[19,37])] 1 ok ⟨cp5,cp19,cp37,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y75 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*75^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*75^3))
    (flat : V*(∏p∈((2*i+1)^2*75^3).primeFactors,(1+p^((2*i+1)^2*75^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*75^3)*(∏q∈S,q)) : P ((2*i+1)^2*75^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=75) _ [7,601]
      [(421875,7,1,[601])] 1 ok ⟨cp7,cp601,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y77 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*77^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*77^3))
    (flat : V*(∏p∈((2*i+1)^2*77^3).primeFactors,(1+p^((2*i+1)^2*77^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*77^3)*(∏q∈S,q)) : P ((2*i+1)^2*77^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=77) _ [3]
      [(456533,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y79 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*79^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*79^3))
    (flat : V*(∏p∈((2*i+1)^2*79^3).primeFactors,(1+p^((2*i+1)^2*79^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*79^3)*(∏q∈S,q)) : P ((2*i+1)^2*79^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=79) _ [5]
      [(493039,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y81 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*81^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*81^3))
    (flat : V*(∏p∈((2*i+1)^2*81^3).primeFactors,(1+p^((2*i+1)^2*81^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*81^3)*(∏q∈S,q)) : P ((2*i+1)^2*81^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=81) _ [7,41,6481]
      [(531441,7,1,[41,6481])] 1 ok ⟨cp7,cp41,cp6481,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y83 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*83^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*83^3))
    (flat : V*(∏p∈((2*i+1)^2*83^3).primeFactors,(1+p^((2*i+1)^2*83^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*83^3)*(∏q∈S,q)) : P ((2*i+1)^2*83^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=83) _ [3]
      [(571787,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y85 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*85^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*85^3))
    (flat : V*(∏p∈((2*i+1)^2*85^3).primeFactors,(1+p^((2*i+1)^2*85^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*85^3)*(∏q∈S,q)) : P ((2*i+1)^2*85^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=85) _ [3]
      [(614125,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y87 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*87^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*87^3))
    (flat : V*(∏p∈((2*i+1)^2*87^3).primeFactors,(1+p^((2*i+1)^2*87^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*87^3)*(∏q∈S,q)) : P ((2*i+1)^2*87^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=87) _ [5]
      [(658503,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y89 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*89^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*89^3))
    (flat : V*(∏p∈((2*i+1)^2*89^3).primeFactors,(1+p^((2*i+1)^2*89^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*89^3)*(∏q∈S,q)) : P ((2*i+1)^2*89^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=89) _ [3]
      [(704969,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y91 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*91^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*91^3))
    (flat : V*(∏p∈((2*i+1)^2*91^3).primeFactors,(1+p^((2*i+1)^2*91^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*91^3)*(∏q∈S,q)) : P ((2*i+1)^2*91^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=91) _ [5,79,157]
      [(753571,5,1,[79,157])] 1 ok ⟨cp5,cp79,cp157,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y93 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*93^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*93^3))
    (flat : V*(∏p∈((2*i+1)^2*93^3).primeFactors,(1+p^((2*i+1)^2*93^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*93^3)*(∏q∈S,q)) : P ((2*i+1)^2*93^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=93) _ [7]
      [(804357,7,1,[])] 1 ok ⟨cp7,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y95 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*95^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*95^3))
    (flat : V*(∏p∈((2*i+1)^2*95^3).primeFactors,(1+p^((2*i+1)^2*95^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*95^3)*(∏q∈S,q)) : P ((2*i+1)^2*95^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=95) _ [3]
      [(857375,3,1,[])] 1 ok ⟨cp3,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y97 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*97^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*97^3))
    (flat : V*(∏p∈((2*i+1)^2*97^3).primeFactors,(1+p^((2*i+1)^2*97^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*97^3)*(∏q∈S,q)) : P ((2*i+1)^2*97^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=97) _ [7]
      [(912673,7,1,[])] 1 ok ⟨cp7,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem y99 {P : ℕ→Prop} {i V k : ℕ} {S : Finset ℕ} (cap : ((2*i+1)^2*99^3)≤1000000) (ok : ∀n∈([] : List ℕ),P n) (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*99^3))
    (flat : V*(∏p∈((2*i+1)^2*99^3).primeFactors,(1+p^((2*i+1)^2*99^3).factorization p))*(∏q∈S,(q+1))=2^k*((2*i+1)^2*99^3)*(∏q∈S,q)) : P ((2*i+1)^2*99^3) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact window (P:=P) (j:=0) (y:=99) _ [5]
      [(970299,5,1,[])] 1 ok ⟨cp5,trivial⟩ (by decide +kernel) (by decide +kernel) (by omega) (by omega) five ord flat

/- Every balanced, odd squareful core through one million is on the list of
65 possible values left after the fixed-source multiplicity test. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem bounded_table {c V k : ℕ} (oc : Odd c) (sf : ∀p∈c.primeFactors,2≤c.factorization p)
    (bound : c≤1000000) {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) :
    c∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  let P (n : ℕ) : Prop := n∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ)
  have accept : ∀n∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ),P n := fun _ h=>h
  change P c
  obtain ⟨x,y,rep⟩ := square_cube oc.pos sf
  have xd : x∣c := by rw [rep]; exact (dvd_pow_self x (by decide : 2≠0)).trans (dvd_mul_right ..)
  have yd : y∣c := by rw [rep]; exact (dvd_pow_self y (by decide : 3≠0)).trans (dvd_mul_left ..)
  obtain ⟨i,xi⟩ := oc.of_dvd_nat xd
  obtain ⟨j,yj⟩ := oc.of_dvd_nat yd
  have xp : 0<x := by omega
  have yp : y≤100 := by
    by_contra! large
    have lo := Nat.pow_le_pow_left (show 101≤y by omega) 3
    have step := Nat.mul_le_mul_right (y^3) (show 1≤x^2 from Nat.one_le_pow 2 x xp)
    simp only [one_mul] at step
    omega
  have jlo : j<50 := by omega
  have eqx : x=2*i+1 := by omega
  have eqy : y=2*j+1 := by omega
  rw [rep,eqx,eqy] at bound ord flat ⊢
  interval_cases j
  · exact y1 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [1,25,81,121,225,625,3025,5625,9801,27225,30625,32761,50625,60025,75625,180625,194481,290521,342225,455625,483025,540225,600625,680625,765625,819025,950625,990025] _ from by decide +kernel).subset hn)) five ord flat
  · exact y3 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [27,243,2187,3267,6075,16875,54675,64827,114075,151875,177147,204363,264627,583443,826875,845883,884547] _ from by decide +kernel).subset hn)) five ord flat
  · exact y5 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [1125,91125,136125,496125] _ from by decide +kernel).subset hn)) five ord flat
  · exact y7 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [8575,27783,41503,77175,214375,694575] _ from by decide +kernel).subset hn)) five ord flat
  · exact y9 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [455625] _ from by decide +kernel).subset hn)) five ord flat
  · exact y11 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y13 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [54925] _ from by decide +kernel).subset hn)) five ord flat
  · exact y15 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [30375,165375,273375,759375] _ from by decide +kernel).subset hn)) five ord flat
  · exact y17 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y19 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y21 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [9261,83349,231525,453789,750141] _ from by decide +kernel).subset hn)) five ord flat
  · exact y23 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y25 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [765625] _ from by decide +kernel).subset hn)) five ord flat
  · exact y27 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [177147] _ from by decide +kernel).subset hn)) five ord flat
  · exact y29 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y31 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y33 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y35 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y37 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y39 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y41 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y43 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y45 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [91125] _ from by decide +kernel).subset hn)) five ord flat
  · exact y47 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y49 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y51 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y53 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y55 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y57 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y59 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y61 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y63 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y65 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y67 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y69 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y71 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y73 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y75 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y77 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y79 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y81 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y83 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y85 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y87 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y89 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y91 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y93 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y95 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y97 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat
  · exact y99 (P:=P) bound (fun n hn=>accept n ((show List.Sublist [] _ from by decide +kernel).subset hn)) five ord flat

end OMA.CapTable

namespace OMA.MultiCensus
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap0 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣9)
    (bal : C*(∏q∈Q,(q+1))=2^t*9*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,13}:Finset ℕ))
    (low : (10*(9:ℚ)/64)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(9:ℚ)/64) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(17,[11,17]),(26,[23]),(32,[31]),(39,[]),(17,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core225 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣225)
    (flat : (2^a+1)*(∏p∈(225:ℕ).primeFactors,(1+p^(225:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*225*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(225:ℕ).primeFactors,(1+p^(225:ℕ).factorization p))=260 by decide +kernel] at flat
  exact original (T:=({7,13}:Finset ℕ)) (F:=({3,5,7,13}:Finset ℕ)) (X:=64) (d:=9) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap1 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5)
    (bal : C*(∏q∈Q,(q+1))=2^t*5*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7}:Finset ℕ))
    (low : (10*(5:ℚ)/32)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(5:ℚ)/32) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(8,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core1125 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣1125)
    (flat : (2^a+1)*(∏p∈(1125:ℕ).primeFactors,(1+p^(1125:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*1125*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(1125:ℕ).primeFactors,(1+p^(1125:ℕ).factorization p))=1260 by decide +kernel] at flat
  exact original (T:=({7}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=32) (d:=5) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_singleton] at h; subst q; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap2 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣45)
    (bal : C*(∏q∈Q,(q+1))=2^t*45*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,79,157,313}:Finset ℕ))
    (low : (10*(45:ℚ)/256)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(45:ℚ)/256) : False := by
  let primes : Array ℕ := #[127,103,31,61,43,73,47,37,23,19,29,11,13,17,41,7]
  let rows : List (ℕ×List ℕ) := ([[13,15,11],[25,11,12,13,9,8],[32,12,9,8,10,2],[33,9,8,10,2],[42,8,2,7],[53,2,7,4],[84,7,4,3],[108,4,3,5,1],[128,3,5,1,0],[139,5,1,0],[172,1,0],[206,0],[294],[238],[161,0],[221],[187],[134,1,0],[154,0],[210],[180],[128,0],[170],[150],[128,5,1,0],[128,1,0],[140,0],[188],[164],[128,0],[155],[138],[126,1],[128,0],[150],[120],[103,3,1],[124,1],[128,0],[148],[115],[97],[64,4],[79,5],[91],[63],[62,7,4,6,3],[74,4,6,3,5],[89,6,3,5],[109,3,5,1],[128,5,1,0],[128,1,0],[143,0],[193],[167],[128,0],[158],[141],[128,1,0],[128,0],[153],[136],[122],[104,5,1],[121,1],[128,0],[144],[115],[101],[88,3,5],[102,5],[118,1],[128,0],[141],[99],[84,5],[95],[82],[72,6,3],[85,3],[98],[82],[71,3],[80],[69],[48,4,6],[56,6],[65],[55],[40,2],[59,4],[68,3],[76],[32,2],[45,4],[51],[47,4,6],[53,6],[59],[52],[32,8,2],[36,2],[52,7,4],[60,4],[70,3],[78,5],[88],[59],[43,7,14,4],[48,14,4,6],[44,4],[50],[54,6],[61,3],[67],[53],[41],[47,6],[52],[32,2],[41],[29],[35],[32,13,9,8,10,2],[30,9],[32,2],[42,7],[49],[32,8,2],[34,2],[49,7,6],[56,6],[63,3],[70],[54],[41,7],[45],[32,10,2],[32,2],[36],[39],[29],[34],[22,9],[27],[29,8],[32,2],[36],[28],[16]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core5625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣5625)
    (flat : (2^a+1)*(∏p∈(5625:ℕ).primeFactors,(1+p^(5625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*5625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(5625:ℕ).primeFactors,(1+p^(5625:ℕ).factorization p))=6260 by decide +kernel] at flat
  exact original (T:=({79,157,313}:Finset ℕ)) (F:=({3,5,79,157,313}:Finset ℕ)) (X:=256) (d:=45) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap3 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣49)
    (bal : C*(∏q∈Q,(q+1))=2^t*49*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,79,157,313}:Finset ℕ))
    (low : (10*(49:ℚ)/256)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(49:ℚ)/256) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(8,[3]),(23,[11,13,23]),(32,[13,31]),(34,[31]),(56,[43]),(66,[61]),(76,[]),(37,[]),(32,[23,31]),(32,[31]),(43,[]),(35,[]),(28,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core30625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣30625)
    (flat : (2^a+1)*(∏p∈(30625:ℕ).primeFactors,(1+p^(30625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*30625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(30625:ℕ).primeFactors,(1+p^(30625:ℕ).factorization p))=31300 by decide +kernel] at flat
  exact original (T:=({79,157,313}:Finset ℕ)) (F:=({5,7,79,157,313}:Finset ℕ)) (X:=256) (d:=49) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap4 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣81)
    (bal : C*(∏q∈Q,(q+1))=2^t*81*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,19,37,73}:Finset ℕ))
    (low : (10*(81:ℚ)/512)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(81:ℚ)/512) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2,5}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(23,[11,17,23]),(30,[17,23]),(28,[23]),(32,[31]),(37,[]),(32,[31]),(37,[]),(20,[]),(26,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core91125 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣91125)
    (flat : (2^a+1)*(∏p∈(91125:ℕ).primeFactors,(1+p^(91125:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*91125*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(91125:ℕ).primeFactors,(1+p^(91125:ℕ).factorization p))=91980 by decide +kernel] at flat
  exact original (T:=({7,19,37,73}:Finset ℕ)) (F:=({3,5,7,19,37,73}:Finset ℕ)) (X:=512) (d:=81) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap5 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣6075)
    (bal : C*(∏q∈Q,(q+1))=2^t*6075*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,31,61,79,157,313}:Finset ℕ))
    (low : (10*(6075:ℚ)/32768)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(6075:ℚ)/32768) : False := by
  let primes : Array ℕ := #[127,103,47,73,59,67,43,53,71,29,137,109,41,37,23,89,101,19,131,113,83,17,151,229,191,107,11,13,173,7,367,271]
  let chunks : List (List (ℕ×List ℕ)) := ([[[27,29,26,21,17,14],[35,26,27,21,17,14,9],[43,27,21,17,14,9,12,6],[54,21,17,14,9,6,2,7],[58,17,14,9,6,2],[74,14,9,13,6,2,4,5,8],[95,9,13,6,2,4,5],[106,13,6,5,1],[128,6,5,3,1,0],[146,5,3,1,0],[179,3,1,0],[224,1,0],[272,0],[386,30],[418],[305],[208,0],[281],[236],[175,1,0],[204,0],[274,31],[296],[231]],
    [[166,0],[217],[189],[133,3,1,0],[157,1,0],[179,0],[237],[204],[149,0],[193],[170],[132,1,0],[147,0],[189],[168],[128,0],[160],[144],[128,5,1,0],[128,1,0],[143,0],[183,22],[201],[163,22]],
    [[176],[128,0],[154,22],[166],[139],[121,1],[128,0],[141],[115],[116,6,2,4,5,3,16,1,11],[128,2,4,5,3,16,1,0],[148,5,3,1,0],[175,3,1,0],[211,1,0],[246,0,23],[326,23],[313],[229],[273,23],[258],[199,0],[256,23],[240],[221]],
    [[172,1,0],[195,0],[251,23],[235],[218],[164,0],[207],[184],[128,5,3,1,0],[143,3,1,0],[170,1,0],[196,0],[263],[223],[161,0],[209],[183],[141,1,0],[158,0],[206],[180],[134,0],[172],[154]],
    [[139,3,1,0,10],[160,1,0,10],[180,0,10],[228,10,24],[223],[247,23],[231],[170],[201,10,24],[193],[215],[150],[153,0,10],[191,10,24],[183],[204],[143],[172,10],[163],[137],[137,16,1,0,10],[130,1,0],[145,0],[187]],
    [[166],[151,0,10],[189,10],[181],[141],[170,10],[161],[137],[128,1,0],[128,0],[158],[143],[132,0],[163,10],[154],[148,10],[139],[128,5,3,1,11,0],[136,3,1,11,0],[157,1,11,0],[176,11,0],[170,0],[223],[222]],
    [[150,0],[193],[196],[150,11,0],[143,0],[183],[187],[128,0],[163],[168],[135,1,11,0],[148,11,0],[141,0],[180],[185],[128,0],[161],[166],[130,11,0],[128,0],[154],[160],[128,0],[139]],
    [[146],[115,5,3,1],[128,3,1,0],[128,1,0],[143,0],[184],[163],[128,0],[156],[141],[128,1,0],[128,0],[154],[139],[127,0],[134],[128,3,1,11,0],[128,1,11,0],[139,11,0,18,10],[131,0],[167,10],[157],[172,18,10],[164]],
    [[163],[131],[137],[128,0],[150,10],[139],[156,18,10],[148],[147],[128,11,0],[128,0],[144,10],[137],[150,18,10],[142],[141],[124],[138,18,10],[131],[137],[128,16,1,11,0],[123,1,11],[128,11,0],[127,0]],
    [[135],[143],[113],[128,11,0],[128,0],[142,10],[137],[149,18,10],[140],[139],[122],[136,18],[131],[108,1],[118,11],[109],[126,11],[118],[109],[113,2,4,5,16,1,19],[128,5,1,0],[131,1,0],[144,0],[179,22]],
    [[194],[162,22],[174],[128,0],[154,22],[164],[141],[111,5,1],[128,1,0],[128,0],[150],[136],[122],[128,1,19,0],[128,19,0],[128,0],[138],[145,10],[137],[119],[134],[105,1],[114],[122,19]],
    [[113],[113],[111,5,1,11],[125,1,11],[128,11,0],[128,0],[136],[143],[117],[120,11],[112],[109],[92,5],[104,1],[113],[106,1],[114,11,19],[109],[113],[77,13,6,2,5],[93,6,2,5,3],[113,2,5,3,16,1],[128,5,3,1,0],[135,3,1,0]],
    [[160,1,0],[183,0],[243],[208],[152,0],[197],[173],[134,1,0],[150,0],[193],[171],[128,0],[163],[147],[128,3,1,0],[128,1,0],[139,0],[178,28],[173],[159],[128,0],[152],[138],[128,16,1,0]],
    [[120,1],[128,0],[144],[128,0],[150],[136],[104,1],[115],[124],[111,5,3,1],[128,3,1,0],[128,1,0],[136,0],[174],[155],[128,0],[149],[135],[126,1],[128,0],[147],[121],[105,3,1],[119,1]],
    [[128,0],[138,18],[131],[114],[104,16,1],[101],[113],[90,2,5],[107,5,1],[123,1],[128,0],[143],[117],[102],[89,5],[100],[85],[86,6,2,4,5,8,3],[100,2,4,5,8,3,15],[117,4,5,3,16,1],[117,5,3,1],[128,3,1,0],[130,1,0],[146,0]],
    [[187],[166],[128,0],[159],[143],[128,1,0],[128,0],[157],[141],[128,0],[136],[128,3,1,0],[129,1,0],[141,0],[175],[158],[128,0],[152],[140],[128,16,1,0],[125,1],[128,0],[145],[128,0]],
    [[151],[138],[110,1],[120],[128,0],[134],[97,5,3],[110,3,1],[126,1],[128,0],[146],[121],[109,16,1],[101],[120],[112,8,3,15,1],[108,3,1],[122,1],[128,0],[142],[118],[125,15,1],[99],[128,0]],
    [[142],[89],[121],[95,3],[106,1],[116],[111,15,16,1],[89],[103,1],[112],[120],[89],[99,4,5,3],[96,5,3],[108,3,1],[124,1],[128,0],[144],[119],[107,1],[117],[110,3,1,11],[123,1,11],[128,11,0]],
    [[126],[140,18],[131],[115],[119,11],[110],[109],[109,16,1,11],[101],[118,11],[109],[109],[82,5,3],[91,3],[102],[90],[94,8,3,15],[89,3],[99],[104,15,1],[89],[112,11],[109],[89]],
    [[81,3],[89],[94,15],[89],[84,2,4,5,8],[96,4,5],[93,5],[105,1],[115],[107,1],[115,19],[113],[80,5],[89],[92,8,15],[87],[89],[79],[83,4,5],[79,5],[88],[91],[70,5],[76]],
    [[80,8],[75],[71],[71,9,6,2,4,5],[73,6,5],[85,5],[95],[80],[80,2,4,5],[91,5],[100],[76,5],[83],[87],[79,5],[86],[66],[76],[58,6,2],[65,2,4],[74,5],[81],[60],[65]],
    [[64,2,4],[71,4,5],[67,5],[73],[77],[60],[64,4],[59],[65,14,9,13,6,2,7,4],[79,9,13,6,2,7,4,8],[82,13,6,2,8],[97,6,2,8,3],[116,2,8,3,1],[128,3,1,0],[134,1,0],[148,0,10],[184,10,28],[176],[173],[137],[166,10],[157],[129,0],[159,10]],
    [[150],[145,10],[137],[112,3,1],[128,1,0],[128,0],[149],[135],[123],[128,1,0],[128,0],[148,10],[139],[136],[126],[114,3,1],[128,1,0],[128,0],[146,18,10],[137],[137],[134,18],[131],[124]],
    [[92,3],[103,1],[112],[107,1],[116],[95,2,8],[111,1],[120,19],[113],[90],[94],[77],[90,6,2,7,4,8,3,15],[103,2,7,4,8,3,15,1],[120,4,8,3,15,1],[120,3,1],[128,1,0],[128,0],[154,10],[145],[141,10],[137],[128,0],[136]],
    [[117,3,1],[128,1,0],[128,0],[150],[138],[127,0],[133],[128,15,1,0],[110,1],[121],[128,0],[149,10],[141],[138,10],[137],[98],[128,0],[134],[88,3],[98],[101,8,3],[97,3],[109,1],[119]],
    [[112,1],[122],[99,3],[110,1],[119],[113,15,1,25],[92],[122,25],[107],[107],[89],[110,25],[107],[102,4,8,3,15],[100,3],[111,1],[120],[98,3],[108,1],[117,11],[109],[112,15,1,11],[91],[120,11]],
    [[113],[109],[89],[76,3],[83],[87,8,3],[82,3],[90],[95],[86,3],[93],[98,15],[89],[89],[88,2,7,4,8],[100,4,8,15],[98],[96],[89],[74],[85,8],[80],[84],[87,4,8]],
    [[84],[83],[65],[75,8],[71],[74],[66,13,6,2,7],[75,6,2,7,8,3],[86,2,7,8,3],[98,8,3],[93,3],[104,1],[114],[109,1],[117],[69],[80,3],[88],[94],[85,8,3],[79,3],[87],[92],[60]],
    [[71],[81],[74,2,7,8],[83,8],[78],[59],[71],[73,8],[71],[53],[73,6,2,7,4,8,3],[81,2,7,4,8,3],[91,7,4,8,3,15],[76,3],[83],[88,8,3],[83,3],[91],[96],[86,3],[94],[98,15],[89],[89]],
    [[67,4],[62],[78,8,3],[72],[84],[77,3],[83],[87],[81,7,4,8,3],[67],[77,8,3],[71],[83],[76,3],[82],[86],[60,4],[59],[69],[71],[78],[72,2,7,4,8],[79,7,4,8],[65]],
    [[75,8],[71],[74],[59,4],[59],[68],[71],[71,7,4,8],[58],[67],[71],[53],[61],[63,9,6,2,7,4],[63,6,2,4],[71,2,4,8],[79,4],[75],[66],[71],[70,4],[66],[59],[69,2,7,4]],
    [[76,4,8],[72],[71],[56],[65],[68,4],[65],[53],[59],[53,6,2,7],[58,2,7],[64,4],[59],[53],[58],[53],[58,2,7],[63,7,4],[53],[59],[53],[58,7],[53],[53]],
    [[45,17,14,9,12,6],[53,14,9,13,12,6,2],[64,9,13,12,6,2,4],[64,13,6],[75,6,5,3],[87,5,3],[98,3],[110],[97],[82,3],[91],[82],[73,5],[80],[72,12,6,2,4,5],[71,6,5],[81,5,3],[90,3],[101],[90],[77,3],[85],[82,2,4,5,3],[93,5,3]],
    [[103,3],[114],[102],[78,5,3],[86,3],[95],[85],[89,3,20],[98,20],[91],[83],[89,20],[83],[81,5,3],[88,3],[96],[88],[68,5],[74,3],[80],[78,3],[84,20],[83],[61,6]],
    [[69,5],[75],[71,2,4,5],[79,5],[86],[66],[76],[70,5],[76],[59],[53,13,12,6,2],[59,12,6,2],[56,6],[64],[67,2,5],[76,5,3],[83,3],[92],[82],[73,3],[79],[66],[49,6],[55]],
    [[58,2],[65],[58],[59,12,6,2,4],[57,6,2],[63,2,4],[71,5],[78,3],[85],[59],[63],[66,2,4],[73,4,5,3],[68,5],[74,3],[81],[79,3],[85,20],[83],[78],[61],[65,4],[60],[59]],
    [[50,6,2],[56,2],[62],[55],[58,2],[64,4],[59],[58],[52,9,12,6,2],[51,6],[56],[49,6],[54],[56,2],[62],[56],[43,12,6],[41],[47,2],[51],[42],[48,2],[52],[50,14,9,13,12,6,2]],
    [[58,9,13,12,6,2,7],[58,13,12,6,2],[65,12,6,2],[62,6,2],[70,2],[80,3],[88],[70],[72,2,8],[81,3],[87,20],[83],[71],[71],[55,6,2],[61,2],[68],[60],[63,2],[70],[63],[64,12,6,2,7,4],[62,6,2,4],[69,2,4]],
    [[76,4,3],[72],[82],[64],[68,4],[63],[59],[70,2,7,4],[77,4,8,3],[74,3],[79],[72],[83,20],[83],[57],[66],[70,4],[66],[53],[60],[55,6,2],[61,2,4],[67,4],[62]],
    [[59],[60,4],[59],[63,2,7,4],[69,4],[65],[53],[59],[62,4],[59],[53],[49,13,12,6,2],[54,12,6,2,7],[51,6,2],[57,2],[63],[56],[59,2,7],[65],[53],[59],[53],[46,6],[50,2]],
    [[55],[53,2,7],[58],[53],[53],[55,12,6,2,7],[52,6,2],[57,2,7],[62,4],[59],[53],[57],[59,2,7,4],[64,7,4],[53],[60],[53],[59],[59,7,4],[53],[59],[53],[48,6,2],[51,2]],
    [[56],[51],[54,2,7],[58,7],[53],[53],[54,7],[53],[49,9,12,6,2],[48,12,6,2],[45,6],[49,2],[53],[52,2],[56],[51],[46,6],[50,2],[54],[53,2,7],[56],[53],[52],[42,12]],
    [[41],[41],[46],[42,21,17,14,9],[43,17,14,9],[51,14,9,13,2],[60,9,13,2,4],[60,13,2],[69,2,5],[79,5,3],[87,3],[97],[86],[76,3],[83],[67,5],[73],[68,2,4,5],[75,4,5,3],[71,5],[78,3],[85],[82,3],[89]],
    [[81],[63],[73,8,3],[71],[78],[66,4],[61],[59],[50,13,2],[56,2],[62],[54],[56,2,7],[61,4],[59],[53],[55],[49,9,2],[48,2],[52],[53],[41],[48,14,9,13,2],[55,9,13,2,7]],
    [[55,13,2,7],[61,2,7],[67],[53],[60],[53],[61,2,7,4],[66,7,4],[54],[62],[53],[59],[60,7,4],[53],[59],[53],[47,13,2],[52,2],[56,7],[53],[51],[52,2],[56,7],[53]],
    [[52],[47,9,2],[46],[50],[40],[35,17,14,9],[40,14,9,13],[46,9,13,12],[44,13,12],[49,12,2],[45],[53],[41],[50,12,2],[47,2],[51],[54],[43],[38,13],[42,12],[41],[44,12],[41],[39,9]],
    [[37],[33],[40,14,9,13],[44,9,13,12],[43,13,12],[46,12],[43],[41],[48,12,2],[45],[51],[41],[38,13],[41,12],[41],[42,12],[41],[39,9],[37],[33],[32,21,17,14,9],[32,17,14,9],[32,14,9],[34,9]],
    [[32],[32],[32,9],[32],[30],[32,14,9],[34,9],[32],[32],[32,9],[32],[31],[27,17,14],[30,14,9],[32,9],[30],[29],[29,9],[29],[30,14,9],[32,9],[31],[29],[30,9]],
    [[29]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.segment_by (OMA.MultiPrimePrefix.gcd_reject ({30030,210,77}:Finset ℕ)) (by decide) pr bal off low high
    (show ∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 from ⟨_,List.mem_singleton_self _,initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)⟩)
    (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro idx lim
    change idx<49 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core151875 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣151875)
    (flat : (2^a+1)*(∏p∈(151875:ℕ).primeFactors,(1+p^(151875:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*151875*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(151875:ℕ).primeFactors,(1+p^(151875:ℕ).factorization p))=152744 by decide +kernel] at flat
  exact original (T:=({31,61,79,157,313}:Finset ℕ)) (F:=({3,5,31,61,79,157,313}:Finset ℕ)) (X:=32768) (d:=6075) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap6 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣2187)
    (bal : C*(∏q∈Q,(q+1))=2^t*2187*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,17,67,83,331,661}:Finset ℕ))
    (low : (10*(2187:ℚ)/16384)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(2187:ℚ)/16384) : False := by
  let primes : Array ℕ := #[137,127,191,71,487,257,107,131,283,281,367,53,383,61,211,47,421,197,31,43,23,263,11,317]
  let chunks : List (List (ℕ×List ℕ)) := ([[[53,22,20,18,15,11],[79,20,18,19,15,11,3],[104,18,19,15,11,3],[132,19,15,11,13,3,6,1,7],[163,15,11,13,3,6,1,0],[207,11,13,3,6,1,0,2],[204,13,1,0,2],[282,1,0,2,14,5,9],[403,0,2,14,5,9,23,10,12],[437,14],[512,16,4],[512,4],[528],[512],[474,14,10],[512,10,16,4],[529,16,4],[580,4],[634],[573],[522,4],[565],[515],[512,4]],
    [[512],[466,5,9,10,12,16],[459,10,16],[512,16,4],[512,4],[513],[512],[505,4],[512],[453,10,16],[505,16,4],[512,4],[512],[512],[498,4],[512],[512,12,16,4],[512,16,4],[524,4],[567],[518],[512,4],[513],[512]],
    [[511,16,4],[512,4],[512],[512],[506,4],[512],[389,10],[426],[385,10],[422],[380,10],[416],[437,12],[476],[436],[283,14],[327],[321,14],[368,10],[401],[317,5,9],[295],[292],[259]],
    [[281],[275,0,2,14,5],[275,14],[308],[306,14],[341],[303,5,9],[283],[281],[257],[194],[224,14],[246],[261,3,6,1,0,2,5],[296,1,0,2,5,9,8],[406,0,2,5,9,8,10,12],[435,2,5,9,8,12],[512,8,4],[512,4],[543],[512],[424,8],[484],[419,8]],
    [[478],[489,12,4],[512,4],[512],[512],[473],[468,5,9,8,10,12],[461,8,10],[512,10,4],[512,4],[529],[512],[507,4],[512],[456,8,10],[512,10,4],[512,4],[523],[512],[501,4],[512],[512,10,12,4],[512,12,4],[537,4]],
    [[577],[527],[512,4],[525],[512],[508,12,4],[512,4],[512],[512],[506,4],[512],[394,9,8,10,12],[375,8,10],[421,10],[466],[410],[437,10,12],[478,12],[512,4],[512],[476],[426,12],[463],[425]],
    [[390,8,10,12],[433,10,12],[472,12],[512,4],[512],[470],[422,12],[458],[421],[446,10,12],[482,12],[512,4],[512],[480],[436,12],[469],[434],[300,2,5,9,8],[345,8],[384],[277],[281],[329],[333,5,9,8]],
    [[314,8],[346],[312,8],[343],[363],[277],[281],[320],[231,1,0,2],[317,0,2,5,9],[326],[360],[298],[296],[224],[257],[337,0,2,5,9],[347,2,5,9],[391,5,9,12],[378,9],[358],[375],[418],[331,9]],
    [[310],[329],[374,5,9,10],[361,9],[344],[358],[396,12],[420],[323,9],[305],[321],[260,2,5],[287,5,9],[268],[281],[257],[286,5,9],[269],[281],[257],[221,1,0,2],[288,0,2,5,9,8],[289,2,5,9,8],[324,8]],
    [[353],[270],[281],[312],[317,5,9,8],[301,8],[325],[299,8],[323],[341],[270],[281],[307],[214,2],[235],[240],[176,1,0],[232,0,2],[226],[254],[164],[259,0,2,5],[257,2,5],[280,5]],
    [[263],[257],[280,5],[264],[257],[200,2],[216],[222],[151,13,3,1,0],[189,3,1,0],[202,1],[287,14,8],[324,8],[358],[314],[251,0,2,14],[248,2,14],[277,14],[311],[274,5],[257],[277,14,5],[306,5],[286]],
    [[257],[274,5],[257],[178],[152,1],[207],[195,0,2],[186],[210],[138],[195,3,6,1,0,2],[205,6,1,0,2],[170,1],[235],[265,0,2,5],[263,2,5],[292,5,8],[272],[315],[257],[290,5,8],[273],[309],[257]],
    [[197,2],[215],[222],[165,1,0],[215,0,2],[208,2],[228],[234],[153],[242,0,2],[238,2],[258,5],[257],[260,5],[257],[187],[208],[166,6,1,0],[133,1],[178],[209,0,2],[202,2],[218],[224]],
    [[156],[135,1],[172,0],[162],[199,0,2],[192,2],[205],[211],[154],[160,11,13,3,6,1,7,0],[147,13,1,7,0],[183,1,7,0],[243,7,0,2,14],[240,14],[265],[238,14],[263],[267,14],[293],[264,21],[263],[173],[172],[190,7,0]],
    [[181],[180],[135],[137],[190,3,6,1,7,0],[200,1,7,0,2,17],[257,7,0,2,17],[256,0,2],[253],[283,8],[304],[254,2],[281],[280,21],[263],[210],[192,0,2],[181],[209],[191,2],[208],[216],[197],[161,1,7,0]],
    [[209,7,0,2],[202],[201],[227],[149],[148],[236,7,0,2,17],[233,0,2],[228,2],[249],[252],[232,2,17],[251,17],[204],[197],[253,17],[212],[197],[183,0],[173],[182],[162,1,7,0],[204,7,0,2,17],[197,0,2]],
    [[188],[213],[196,2],[212],[218],[197],[152,0],[140],[152],[132,1,7],[168,7,0],[159],[158],[131],[195,7,0,2],[188,0],[180],[188],[206,17],[197],[151,0],[141],[151],[128,13,3,1]],
    [[139,3,1,7,0],[138,1],[186],[178,7,0],[169,0],[157],[168],[131],[137],[128,1],[148],[148,7,0],[138,0],[137],[137],[152,3,6,1,7,0],[154,6,1,7,0],[128,1],[162],[192,7,0,2],[185,0],[175],[184],[205,17]],
    [[197],[144,0],[137],[143],[128,1],[159,7,0],[149,0],[137],[149],[185,7,0],[178,0],[170],[178],[144,0],[137],[143],[131,6,1,7],[125],[161,7,0],[152,0],[142],[152],[131],[128,1]],
    [[135,7],[131],[159,7,0],[151,0],[142],[151],[131],[125,15,11,3,6],[129,11,3,6,1],[128,1],[145,0],[137],[128,1],[161,0],[150],[122],[158,0],[149],[107,3],[101],[122,6],[107],[107],[123,11,3,6]],
    [[105],[120],[107],[86,3],[78],[99],[110,19,15,11,13,3,6],[128,15,11,13,3,6,1],[134,11,13,3,6,1],[128,13,3,1],[141,3,1],[141,1],[190],[182],[128,1],[151],[150],[155,3,6,1],[156,6,1],[128,1],[165],[196,2],[209],[128,1]],
    [[162],[188],[132,6,1],[127,1],[135],[163],[128,1],[136],[161],[115,13,3,6],[128,3,6,1],[128,1],[143],[107],[143],[111],[107],[129,3,6,1],[128,6,1],[120],[156],[123],[154],[128,6,1]],
    [[107],[135],[107],[135],[128,11,13,3,6,1],[113,13,3],[128,3,1],[128,1],[139],[140,7],[131],[108],[128,3,6,1],[128,6,1],[117],[153,7],[144],[121],[152,7],[144],[126,6],[107],[107],[134,7]],
    [[131],[95,13,3],[108,3,6],[103],[107],[88],[124,3,6],[121,6],[107],[107],[106],[107],[91,15,11,3],[105,11,3],[87,3],[79],[100],[74,3],[71],[86],[90,11,3],[73,3],[71],[84]],
    [[63],[74],[63,18,15,11],[84,15,11,13,3],[95,11,13,3],[80,13,3],[90,3],[83],[73],[105,3],[101],[90],[70,13],[78,3],[71],[92,3],[88],[80],[70,11],[55],[53],[69,15,11,13],[76,11,13,3],[62,13]],
    [[68],[82,3],[77],[71],[56],[74,3],[71],[58,11],[53],[53]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.blocks (Wits:=({3,5,11,7,13,2,17}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) chunks
  · decide +kernel
  · intro idx lim
    change idx<26 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core177147 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣177147)
    (flat : (2^a+1)*(∏p∈(177147:ℕ).primeFactors,(1+p^(177147:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*177147*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(177147:ℕ).primeFactors,(1+p^(177147:ℕ).factorization p))=177148 by decide +kernel] at flat
  exact original (T:=({5,7,17,67,83,331,661}:Finset ℕ)) (F:=({3,5,7,17,67,83,331,661}:Finset ℕ)) (X:=16384) (d:=2187) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap7 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣289)
    (bal : C*(∏q∈Q,(q+1))=2^t*289*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,17,29,79,157,313}:Finset ℕ))
    (low : (10*(289:ℚ)/2048)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(289:ℚ)/2048) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,11,7,2,5}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(17,[7]),(33,[13,31]),(54,[31]),(99,[61,67]),(124,[67,103]),(128,[103,127]),(138,[127]),(198,[]),(167,[]),(128,[127]),(153,[]),(121,[103]),(128,[127]),(150,[]),(52,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core180625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣180625)
    (flat : (2^a+1)*(∏p∈(180625:ℕ).primeFactors,(1+p^(180625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*180625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(180625:ℕ).primeFactors,(1+p^(180625:ℕ).factorization p))=181540 by decide +kernel] at flat
  exact original (T:=({3,29,79,157,313}:Finset ℕ)) (F:=({3,5,17,29,79,157,313}:Finset ℕ)) (X:=2048) (d:=289) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap8 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣2523)
    (bal : C*(∏q∈Q,(q+1))=2^t*2523*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,29,31,53,61,211,421}:Finset ℕ))
    (low : (10*(2523:ℚ)/16384)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(2523:ℚ)/16384) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(19,[7,11]),(32,[11,13,23]),(43,[13,43]),(71,[43]),(89,[]),(49,[]),(40,[23]),(51,[]),(35,[]),(25,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core204363 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣204363)
    (flat : (2^a+1)*(∏p∈(204363:ℕ).primeFactors,(1+p^(204363:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*204363*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(204363:ℕ).primeFactors,(1+p^(204363:ℕ).factorization p))=205448 by decide +kernel] at flat
  exact original (T:=({5,31,53,61,211,421}:Finset ℕ)) (F:=({3,5,29,31,53,61,211,421}:Finset ℕ)) (X:=16384) (d:=2523) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap9 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣8575)
    (bal : C*(∏q∈Q,(q+1))=2^t*8575*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,43,79,157,313}:Finset ℕ))
    (low : (10*(8575:ℚ)/65536)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(8575:ℚ)/65536) : False := by
  let primes : Array ℕ := #[127,139,223,103,193,181,97,277,151,487,61,73,31,37,19,13]
  let rows : List (ℕ×List ℕ) := ([[41,15,14,12],[59,14,12],[84,12,13],[128,13,10,6,3,0],[152,10,11,6,3,0,1],[191,11,6,3,0,1,5],[244,6,3,0,1,5,2],[257,3,0,4],[341,0,4],[512,4,9],[579,9],[642],[512],[414],[385,4],[462],[296],[303,0,1,2],[441,1,2],[488,2,7,9],[512,7,9],[574,9],[636],[534],[512,9],[514],[512],[512,9],[512],[309,2,7],[358,7],[411],[347],[342],[338,1,5,2],[351,5,2,7],[348,7],[398],[403,7],[459],[392],[335,2],[382],[379],[238,5,2],[219],[266],[229,2],[255],[268],[191,3,0],[233,0,4],[342,4],[401],[265],[268,4],[303],[226,0,1,2],[309,1,2],[315,2,7],[356,7],[399],[347],[343],[218],[247],[255,1,5,2],[251,5,2],[237],[277,7],[302],[243,2],[267],[277],[180],[181],[184,6,3,0,1,5],[181,3,0],[220,0,4],[318,4],[369],[248],[253,4],[284],[215,0,1],[292,1,2],[294,2,7],[330,7],[367],[323],[322],[206],[243,1,5,2],[238,5,2],[223],[261],[230,2],[252],[264],[172],[181],[146,3,0],[169,0],[234,4],[260],[197,4],[215],[173,0,1],[228,1,2],[221],[245],[161],[197,1,5],[188,5],[181],[183],[139],[135,6,3,0],[128,3,0],[144,0],[195,8,4],[218,4],[240],[212],[168,8],[186],[151,0,1,8],[195,1,8],[185,8],[206],[214],[139],[164],[172,1,8],[161,8],[177],[187,5],[181],[128,3,0],[128,0],[154,8],[168],[137],[128,0],[159,1,8],[148],[172],[143,1],[139],[108,11,6,3],[126,6,3],[116,3],[128,0],[144],[128,0],[151,1],[139],[97],[120],[87,10],[98,6],[97],[52,12,13],[75,13,10],[89,10,11],[101,11,6],[114,6],[105],[97],[99,6],[97],[83],[60],[57]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,11,7,13,19,2,17}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core214375 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣214375)
    (flat : (2^a+1)*(∏p∈(214375:ℕ).primeFactors,(1+p^(214375:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*214375*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(214375:ℕ).primeFactors,(1+p^(214375:ℕ).factorization p))=215344 by decide +kernel] at flat
  exact original (T:=({3,11,43,79,157,313}:Finset ℕ)) (F:=({3,5,7,11,43,79,157,313}:Finset ℕ)) (X:=65536) (d:=8575) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap9

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap10 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣9801)
    (bal : C*(∏q∈Q,(q+1))=2^t*9801*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,11,23,31,61,137,547}:Finset ℕ))
    (low : (10*(9801:ℚ)/65536)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(9801:ℚ)/65536) : False := by
  let primes : Array ℕ := #[127,131,103,47,53,71,67,43,101,17,191,41,107,83,7,13]
  let rows : List (ℕ×List ℕ) := ([[32,14,9],[58,15,9,11,7,3,4],[82,9,7,3,4,5],[106,7,3,6,5,8,2],[128,3,6,5,8,2,0],[137,6,8,2,0,1],[165,2,0,1],[190,0,1],[253,1,10],[251],[279],[180],[216,1,10],[209],[234],[154],[129,2,0],[147,0],[199],[172],[154,0,1],[200,1,10],[192],[216],[142],[176,1],[166],[131],[128,5,2,0],[128,2,0],[143,0],[193],[167],[143,0,1],[184,1],[175],[131],[163,1],[153],[128,2,0],[128,0],[156],[138],[124,2],[128,0],[148,1],[136],[128,0],[154,1],[144],[139,1],[131],[128,6,8,2,0],[128,2,0],[140,0,1],[179,1],[170],[131],[159,1],[150],[121,2],[128,0],[144],[128,0],[151,1],[141],[137,1],[131],[122,5,2],[118,2],[128,0],[141],[128,0],[141,1],[131],[101],[101],[116],[95,3,4,5],[111,4,5,2,12],[93],[107,2],[117],[120,12],[107],[107],[78],[90],[94,4,5],[77],[89],[66],[77],[64,11,7,3],[61,7,3],[71,3,6],[84,6],[96],[80],[70,6],[79],[73,3,6,5],[84,6,13],[93,13],[86],[83],[80,5],[74],[71],[72,6],[79],[55,7,3,4],[61,3,4],[68],[53],[60],[53],[64,3,4],[70,4],[55],[53],[63,4],[53],[53],[32]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core264627 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣264627)
    (flat : (2^a+1)*(∏p∈(264627:ℕ).primeFactors,(1+p^(264627:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*264627*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(264627:ℕ).primeFactors,(1+p^(264627:ℕ).factorization p))=266936 by decide +kernel] at flat
  exact original (T:=({5,23,31,61,137,547}:Finset ℕ)) (F:=({3,5,11,23,31,61,137,547}:Finset ℕ)) (X:=65536) (d:=9801) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap11 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣2401)
    (bal : C*(∏q∈Q,(q+1))=2^t*2401*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,191}:Finset ℕ))
    (low : (10*(2401:ℚ)/16384)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(2401:ℚ)/16384) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2,5}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(30,[13]),(32,[31]),(43,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core453789 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣453789)
    (flat : (2^a+1)*(∏p∈(453789:ℕ).primeFactors,(1+p^(453789:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*453789*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(453789:ℕ).primeFactors,(1+p^(453789:ℕ).factorization p))=470624 by decide +kernel] at flat
  exact original (T:=({5,11,191}:Finset ℕ)) (F:=({3,5,7,11,191}:Finset ℕ)) (X:=16384) (d:=2401) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap11

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap12 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣729)
    (bal : C*(∏q∈Q,(q+1))=2^t*729*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,19,37,73,79,157,313}:Finset ℕ))
    (low : (10*(729:ℚ)/4096)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(729:ℚ)/4096) : False := by
  let primes : Array ℕ := #[71,127,103,137,67,61,47,53,43,131,31,101,107,191,23,41,83,17,11,13,257,7,281]
  let chunks : List (List (ℕ×List ℕ)) := ([[[26,21,18,17,14],[34,18,19,17,14,10],[43,19,17,14,10,15,8],[55,17,14,10,8,6,7],[60,14,10,8,6,7],[76,10,8,6,4,0],[111,8,6,5,4,0,11,2],[128,6,5,4,0,11,2,1],[140,5,4,11,2,1,3],[167,4,11,2,1,3],[202,2,1,3,13],[235,1,3,13],[309,3,13,20,22],[314],[343],[292],[290],[229],[257],[261,3,13,20],[258],[285],[257],[194]],
    [[219],[162,2,1],[186,1],[247],[211],[188,1,3],[240,3,13],[236],[261],[179],[210,3,13],[203],[225],[157],[164,2,1,3],[185,1,3],[235,3,13],[231],[255],[175],[206,3,13],[199],[221],[154]],
    [[133,2,1],[149,1],[192],[170],[155,1,3],[193,3,13],[185],[206],[144],[173,3],[165],[137],[134,4,0,11,2,1],[155,0,2,1,3],[157,2,1],[180,1],[238],[205],[174,1,3],[220,3,13],[214,13],[232],[237],[164]],
    [[194,3,13],[186],[207],[145],[132,2,1],[148,1],[190],[168],[128,2,1],[140,1,3],[180,3],[170],[137],[160,3],[150],[147,1,3],[183,3],[174],[137],[165,3],[156],[132,0,2,1],[130,2,1],[145,1]],
    [[187],[165],[145,1,3],[180,3],[171],[137],[162,3],[153],[128,2,1],[128,1],[156],[141],[128,2,1],[128,1],[149,3],[139],[135],[128,1],[154,3],[145],[141,3],[137],[128,5,4,11,2,1],[131,4,11,2,1,9]],
    [[152,2,1,9,3],[170,1,9,3],[214,9,3,13],[209],[208],[230],[160],[160],[190,9,3],[183],[182],[142],[142],[128,2,1],[137,1],[176],[157],[144,1,9,3],[179,9,3],[171],[170],[134],[137],[162,9,3]],
    [[153],[153],[131],[129,2,1],[142,1,9,3],[176,9,3],[168],[167],[132],[137],[159,9,3],[151],[150],[126,2],[128,1],[146],[128,1],[152,9,3],[143],[142],[139,9,3],[131],[137],[127,4,0,11,2,1]],
    [[128,0,2,1],[128,2,1],[134,1],[171],[153],[135,1,9],[167,9,3],[159,3],[149],[158],[131],[152,9,3],[143,3],[137],[143],[125,2],[128,1],[145],[120,2],[128,1],[139,9,3],[131],[137],[128,1]],
    [[145,9,3],[136],[137],[133,9],[131],[126,0,2],[123,2],[128,1],[143],[128,1],[143,9,3],[134],[137],[107,2],[117],[103,2],[113],[120],[89,6,4,0],[105,4,11,2],[121,2],[128,1],[141,3],[137]],
    [[101],[115],[100,0],[94],[83],[88,4],[98],[84,0],[78],[71],[83,8,6,7,5,4,0],[96,6,7,5,4,0],[112,5,4,0,11,2],[128,4,0,11,2,1],[128,0,2,1],[128,2,1],[136,1],[175],[156],[137,1],[170],[154],[127,2,1],[128,1]],
    [[147],[134],[122,2],[128,1],[141],[128,1],[147],[135],[127,0,2,1],[125,2],[128,1],[145],[128,1],[145],[133],[108,2],[119],[105,2],[114],[122],[79,5,4],[90,4],[104,2],[116]],
    [[89],[108,4,0,11,2,12],[122,0,2,12],[119,2],[128,1],[138],[128,12,1],[107],[139],[107],[104,11,2],[101],[113],[101],[117,12],[107],[107],[107,0,2,12],[103,2],[112],[115,12],[107],[107],[91]],
    [[95,5,4,0],[107,4,0,11,2],[120,0,2],[117,2],[128,1],[136],[128,1],[137,9],[131],[102],[101],[115],[105,0,2],[101],[114],[90],[67,5,4],[75,4],[84],[74],[92,4,0],[102,0],[97],[87]],
    [[91,0],[86],[78],[68,6,7,4],[77,4,0],[85,0],[79],[71],[53],[74,0],[71],[67,4],[73,0],[71],[53],[65,10,8,6,7],[88,8,6,7,5,0],[100,6,7,5,0],[115,7,5,0,2,12],[100,5],[115,2],[127,1],[134],[128,0,2,12,1]],
    [[128,2,1],[128,1],[146,3],[137],[134],[128,12,1],[115],[146,3],[138],[107],[135],[112,2],[121],[123,12],[107],[107],[85,5],[96],[111,0,2,12],[108,2],[116],[119,12],[107],[107]],
    [[96],[99,7,5,0],[84,5],[94],[110,0,2,12],[106,2],[114],[117,12],[107],[107],[95],[73,5],[81],[96,0],[92],[83],[73,6,7,0],[82,7,0],[66],[77],[58],[71],[72,7,0],[57]],
    [[71],[53],[71,8,6,7,5,0],[79,6,7,5,0],[88,7,5,0],[74,5],[82],[97,0],[93],[84],[65,5],[72,0],[71],[86,0],[81],[74],[78,7,5,0],[65,5],[71],[85,0],[80],[74],[58],[77,0]],
    [[72],[71],[60,6,7],[66,7],[53],[53],[60,7],[53],[53],[44,14,10,15,8],[52,10,15,8,6],[70,15,8,6,5,4],[68,8,6,5,4],[79,6,5,4],[91,5,4],[104,4],[119],[102],[88,4],[98],[87],[78,5,4],[87,4],[97]],
    [[86],[75,4],[83],[75],[79,6,5,4,0],[90,5,4,16],[100,4,16],[112,16],[106],[94],[99,16],[93],[83],[87,4,0,16],[96,0,16],[91],[90],[82],[83],[86,0,16],[81],[83],[74],[78,5,4]],
    [[86,4,16],[95,16],[88],[83],[85,16],[83],[76,4,0],[83,0,16],[78],[83],[71],[76,0],[71],[48,8,6],[54,6],[61],[54],[58,6],[64],[57],[58,15,8,6,7],[55,8,6],[62,6,5],[69,5,4]],
    [[76,4],[84],[75],[67,4],[73,0],[71],[61,5],[66],[64,6,7,5],[71,5,4,0],[77,4,0],[84,0,16],[78],[83],[71],[76,0],[71],[71],[53],[69,4],[74,0],[71],[63,5],[68,4]],
    [[74,0],[71],[53],[41],[48,6],[52],[49,10,15,8,6],[63,15,8,6,7,5],[60,8,6,7],[67,6,7,5],[74,5,0],[81,0],[76],[71],[53],[72,0],[71],[66,5],[72,0],[71],[53],[69,6,7,5],[75,7,5,0],[62,5]],
    [[68],[81,0],[77],[71],[56],[74,0],[71],[68,7,5],[56],[73,0],[71],[53],[67],[46,8],[50,6],[55],[53,6,7],[58,7],[53],[53],[53,7],[53],[54,15,8,6,7],[51,8,6]],
    [[56,6,7],[61,7,5],[53],[65],[53],[55,7],[53],[58,6,7],[63,7,5],[53],[67],[53],[58,7],[53],[53],[41],[46],[41,17,14,10],[42,14,10],[49,10,6],[66,6,7,5],[73,5,4,0],[80,4,0],[87,0]],
    [[82],[74],[79,0],[74],[71],[53],[71,4,0],[77,0],[72],[71],[54],[55,6,7],[60,7],[53],[53],[47,10,6],[60,6,7],[65,7,5],[53],[69],[53],[50],[52,6],[55,7]],
    [[53],[34,14,10],[38,10],[49,15,6],[46],[53],[43,15],[41],[38,10],[47,15,6],[44],[50],[42,15],[41],[31,17,14,10],[30,14],[32,10],[36],[32,10],[36],[33],[24,14],[27],[28]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.segment_by (OMA.MultiPrimePrefix.divisor_reject ({3,5,7,11,2,13}:Finset ℕ)) (by decide) pr bal off low high
    (show ∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 from ⟨_,List.mem_singleton_self _,initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)⟩)
    (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro idx lim
    change idx<26 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core455625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣455625)
    (flat : (2^a+1)*(∏p∈(455625:ℕ).primeFactors,(1+p^(455625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*455625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(455625:ℕ).primeFactors,(1+p^(455625:ℕ).factorization p))=456980 by decide +kernel] at flat
  exact original (T:=({19,37,73,79,157,313}:Finset ℕ)) (F:=({3,5,19,37,73,79,157,313}:Finset ℕ)) (X:=4096) (d:=729) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap13 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5445)
    (bal : C*(∏q∈Q,(q+1))=2^t*5445*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,11,31,61,79,157,313}:Finset ℕ))
    (low : (10*(5445:ℚ)/32768)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(5445:ℚ)/32768) : False := by
  let rows : List (ℕ×List ℕ) := ([[25,7,17,19,23],[35,13,17,19,23,29],[44,17,19,23,29,43],[46,19,43],[60,37,43],[71,43,67],[85,67,73],[97,73],[112,103],[125],[96],[80,73],[89],[69,67],[77],[51],[54,23,37,43,47],[66,37,43,47],[77,43,47,73],[91,47,73],[108,73,103],[123,103],[128,127],[142],[118],[101],[89,73],[99],[85],[76,47],[87],[75],[61,43,47],[69,47],[78,73],[86],[68],[60,47],[67],[59],[52,29,43,47],[51,43],[57],[57,47],[64],[57],[42],[48,47],[52],[35,19],[42,37],[47,43],[52],[41,23,37,41],[47,37,41,43,47],[53,41,43,47],[49,43],[55],[58,47],[65],[58],[43,43],[48],[52,47],[57],[51],[45,41,43],[41],[49,47],[53],[41],[39,29],[37],[32],[23,19],[27],[28,23],[32],[28]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core680625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣680625)
    (flat : (2^a+1)*(∏p∈(680625:ℕ).primeFactors,(1+p^(680625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*680625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(680625:ℕ).primeFactors,(1+p^(680625:ℕ).factorization p))=763720 by decide +kernel] at flat
  exact original (T:=({31,61,79,157,313}:Finset ℕ)) (F:=({3,5,11,31,61,79,157,313}:Finset ℕ)) (X:=32768) (d:=5445) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap13

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap14 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣375)
    (bal : C*(∏q∈Q,(q+1))=2^t*375*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,29,31,61,521}:Finset ℕ))
    (low : (10*(375:ℚ)/2048)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(375:ℚ)/2048) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2,7}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(16,[7,11]),(27,[11,13,19,23]),(32,[13,19]),(35,[19]),(43,[37,43]),(48,[43]),(54,[]),(48,[]),(33,[]),(32,[19,23]),(32,[23]),(36,[]),(32,[]),(32,[23]),(32,[]),(31,[]),(20,[19]),(22,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core759375 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣759375)
    (flat : (2^a+1)*(∏p∈(759375:ℕ).primeFactors,(1+p^(759375:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*759375*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(759375:ℕ).primeFactors,(1+p^(759375:ℕ).factorization p))=762744 by decide +kernel] at flat
  exact original (T:=({29,31,61,521}:Finset ℕ)) (F:=({3,5,29,31,61,521}:Finset ℕ)) (X:=2048) (d:=375) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap15 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣125)
    (bal : C*(∏q∈Q,(q+1))=2^t*125*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,13,43,601}:Finset ℕ))
    (low : (10*(125:ℚ)/1024)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(125:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,11,5,7,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(35,[19,31]),(49,[31,37]),(87,[37,61,79]),(122,[61,73,79]),(128,[73,79,127]),(149,[79,127]),(194,[127,157]),(299,[157]),(368,[313]),(417,[]),(229,[]),(217,[199]),(199,[]),(146,[127]),(213,[157]),(246,[]),(168,[]),(128,[79,127]),(139,[127]),(201,[157]),(231,[]),(161,[]),(128,[127]),(158,[157]),(176,[]),(105,[79]),(126,[]),(100,[]),(62,[]),(56,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core765625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣765625)
    (flat : (2^a+1)*(∏p∈(765625:ℕ).primeFactors,(1+p^(765625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*765625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(765625:ℕ).primeFactors,(1+p^(765625:ℕ).factorization p))=781300 by decide +kernel] at flat
  exact original (T:=({3,11,13,43,601}:Finset ℕ)) (F:=({3,5,7,11,13,43,601}:Finset ℕ)) (X:=1024) (d:=125) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap15

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap16 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣189)
    (bal : C*(∏q∈Q,(q+1))=2^t*189*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,79,157,313}:Finset ℕ))
    (low : (10*(189:ℚ)/1024)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(189:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2,5}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(16,[11,13]),(19,[13,17]),(23,[17,23]),(21,[]),(26,[]),(17,[]),(19,[17]),(17,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core826875 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣826875)
    (flat : (2^a+1)*(∏p∈(826875:ℕ).primeFactors,(1+p^(826875:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*826875*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(826875:ℕ).primeFactors,(1+p^(826875:ℕ).factorization p))=876400 by decide +kernel] at flat
  exact original (T:=({79,157,313}:Finset ℕ)) (F:=({3,5,7,79,157,313}:Finset ℕ)) (X:=1024) (d:=189) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap17 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣294849)
    (bal : C*(∏q∈Q,(q+1))=2^t*294849*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,181,8191,16381}:Finset ℕ))
    (low : (10*(294849:ℚ)/2097152)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(294849:ℚ)/2097152) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(32,[11,17,23,31]),(35,[23,31]),(43,[31,43]),(65,[43,61]),(76,[61]),(86,[]),(72,[]),(49,[]),(51,[43,47]),(58,[47]),(65,[61]),(73,[]),(57,[]),(32,[31]),(36,[]),(32,[31]),(42,[]),(36,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core884547 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣884547)
    (flat : (2^a+1)*(∏p∈(884547:ℕ).primeFactors,(1+p^(884547:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*884547*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(884547:ℕ).primeFactors,(1+p^(884547:ℕ).factorization p))=917336 by decide +kernel] at flat
  exact original (T:=({5,7,8191,16381}:Finset ℕ)) (F:=({3,5,7,181,8191,16381}:Finset ℕ)) (X:=2097152) (d:=294849) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap17

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap18 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣1215)
    (bal : C*(∏q∈Q,(q+1))=2^t*1215*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,13,31,61}:Finset ℕ))
    (low : (10*(1215:ℚ)/8192)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(1215:ℚ)/8192) : False := by
  let primes : Array ℕ := #[47,73,43,67,127,53,71,23,29,37,137,19,101,17,59,11,131,79]
  let rows : List (ℕ×List ℕ) := ([[33,15,13,11,7,8],[43,13,11,7,8,2],[45,11,7,8,2],[58,7,9,2,0],[76,9,2,0,3],[95,2,0,3,1],[121,0,3,1,12],[128,3,1,4],[155,1,4],[196,4],[278],[211],[152,4],[207],[168],[128,1,4],[139,4,10],[187,10],[176],[137],[154,10],[142],[128,12,4],[128,4],[145],[152,10],[140],[110],[119,3,1],[128,1,4],[135,4],[182],[151],[128,4],[148],[110,1],[128,4],[138,16,10],[131],[137],[109,12],[101],[92,0,3],[114,3],[128,4],[144],[106],[90,3],[104],[86],[68,2,0,3],[80,0,3,6,1],[96,3,1],[112,1],[128,4],[140],[111,12],[101],[91,6,1],[83,1],[97],[104],[72],[90],[79,3,1],[89,1],[102],[88],[75,6,1],[71],[84],[66,0],[77,3],[87],[65],[55,8,2,0],[54,2],[64],[63,0,14],[72,3],[81,17],[90],[59],[62],[42],[50,0],[55],[52,7,9,2,0],[64,9,2,0,5],[74,2,0,5,6,1],[86,0,5,6,1],[101,6,1],[96,1],[110],[114],[66],[80,1],[90],[95],[85,6,1],[79,1],[88],[94],[56],[71],[81],[73,0,5,6],[83,6],[77],[55],[71],[72,6],[71],[53],[59,2,0,5],[66,0,5],[75,5,6,1],[57],[71],[82],[53],[66,5],[53],[53],[58,0,5],[64,5],[53],[53],[57,5],[53],[50,8,2,0],[49,2,0],[55,0],[62],[54],[56,0,5],[61,14],[59],[53],[55],[41],[47,0],[51],[32,11,7,8],[39,7,9],[46,9],[52,0],[59],[43],[37,8],[34],[32],[38,7,9],[44,9],[49,0],[53,5],[53],[42],[37,8],[35],[32]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core6075 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣6075)
    (flat : (2^a+1)*(∏p∈(6075:ℕ).primeFactors,(1+p^(6075:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*6075*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(6075:ℕ).primeFactors,(1+p^(6075:ℕ).factorization p))=6344 by decide +kernel] at flat
  exact original (T:=({7,13,31,61}:Finset ℕ)) (F:=({3,5,7,13,31,61}:Finset ℕ)) (X:=8192) (d:=1215) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap18

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap19 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣1215)
    (bal : C*(∏q∈Q,(q+1))=2^t*1215*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,13,23,137,547}:Finset ℕ))
    (low : (10*(1215:ℚ)/8192)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(1215:ℚ)/8192) : False := by
  let primes : Array ℕ := #[127,73,71,61,67,47,53,101,131,191,43,31,113,37,59,79,257,107,19,29,17,151,11,281,271]
  let chunks : List (List (ℕ×List ℕ)) := ([[[33,22,20,18,19,11],[43,20,18,19,11,10],[45,18,19,11,10],[58,11,13,10,5],[84,13,10,5,3,4,2],[103,10,5,3,4,2,1,7],[128,5,3,4,2,1,7,0],[133,3,4,1,7,0],[162,4,1,7,0],[203,1,0,9],[263,0,9,16],[370,9,16,23],[430],[354],[350],[297],[257],[273,9,16],[303],[257],[222],[199,7,0,9],[198,0],[281]],
    [[266,9,16],[296,24],[320],[257],[218],[156,0],[213],[212,9],[230],[159,1,0],[194,0,9],[259,9,16],[287],[257],[212],[207,9],[225],[157,7,0],[150,0],[204],[204,9],[220],[128,0],[166]],
    [[170],[128,4,2,1,7,0],[150,2,1,0],[151,1,0],[190,0],[268],[206],[180,0],[238,9],[261,16],[257],[194,9],[209],[128,1,0],[148,0],[201],[164],[148,7,0],[140,0],[188],[190],[128,0],[155],[161]],
    [[128,2,1,0],[128,1,0],[145,0],[197],[161],[145,0],[187],[158],[126,1],[128,0],[158],[128,7,0],[128,0],[150],[156],[120],[136],[126,3,4,1,7],[128,4,1,7,0],[146,1,0,8],[175,0,8],[231,8,9],[226],[252]],
    [[164],[189,8],[180],[134],[144,7,0,8],[136,0],[183],[186,8],[177],[132],[128,0],[152],[157,8],[147],[128,1,0],[142,0,8],[182,8],[173],[131],[155,8],[145],[128,7,0],[128,0],[147]],
    [[153,8],[143],[117],[120,4,2,1,7],[128,2,1,0],[128,1,0],[133,0],[177],[148],[134,0,8],[171,8],[162],[131],[147,8],[137],[116,1],[128,0],[146],[128,7,0],[128,0],[139,8],[131],[145,8],[135]],
    [[111],[118,2,1],[114,1],[128,0],[143],[128,0],[143,8],[133],[98,1],[113],[117,7],[108],[101],[100,5,3,4,2],[121,3,4,7,12],[128,4,7,12,0],[140,12,0],[130,0],[174],[180,21],[196,9],[212],[128,0],[145]],
    [[128,0],[143],[151,21],[163],[128,12,0],[128,0],[141],[149],[112],[113],[116,4,2,7,12],[128,2,12,0],[128,0],[141],[125],[142],[112],[107],[113],[114,2,12],[110],[113],[95],[99,3,4]],
    [[114,4,7,12],[128,12,0],[122],[139,8],[131],[105],[113],[112],[95,4,2],[107,2],[102],[89],[94,2],[88],[78],[68,10,5,4],[80,5,4,2,1],[96,4,1],[112,1],[128,0],[140],[111,7],[101],[91,2,1]],
    [[83,1],[97],[104],[72],[90],[79,4,1],[89,1],[102],[88],[75,2,1],[71],[84],[66,5],[77,4],[87],[65],[42,11],[63,10,5,3],[73,5,3,4],[86,3,4],[100,4],[117],[99],[83,4]],
    [[94],[82],[72,3,4],[82,4],[93],[81],[70,4],[78],[62,10,5,14,3],[70,5,14,3,4],[80,14,3,4,15],[75,3,4],[86,4],[98],[85],[90,4,15],[101,15],[113],[99],[89,15],[98],[88],[65,3],[73,4]],
    [[81],[78,4,2],[86,2,15],[80,15],[88],[94],[71],[77,2],[71],[70,14,3,4],[64,3],[72,4],[80],[77,4],[85,15],[93],[76],[59],[68,4],[74,2],[71],[50,5],[55],[52,11,13,10,5]],
    [[70,13,10,5,6,3],[81,10,5,6,3,2,1],[93,5,6,3,2,1],[108,6,3,2,1,17],[91,3,1],[106,1],[124],[103],[124,2,1,17],[121,1],[128,0],[147],[128,17,0],[111],[146],[107],[104,1],[118],[121,17],[107],[107],[76,3,1],[87,1],[98]],
    [[85],[105,2,1],[100,1],[113],[116,17],[107],[88,1],[98],[103],[92,6,3,2,1],[75,3,1],[85,1],[97],[84],[103,2,1],[99,1],[111],[114,17],[107],[87,1],[96],[101],[65,3],[73,1]],
    [[80],[89,2,1],[84,1],[93],[98],[76,1],[83],[88],[79,5,6,3,2],[90,6,3,2],[73,3],[83],[100,2],[96],[85],[64,3],[71],[87,2],[82],[74],[79,6,3,2],[63,3],[70],[86,2]],
    [[81],[73],[56],[77,2],[71],[59,10,5,6],[66,5,6],[75,6,2,1],[57],[71],[82],[53],[66,6],[53],[53],[58,5,6],[64,6],[53],[53],[57,6],[53],[41,11],[56,10,5,6],[62,5,6,3]],
    [[70,3],[77,2],[71],[53],[68],[61,3],[67],[53],[56,10,5,6],[62,5,6,14,3],[68,6,14,3],[53],[63,3],[69],[74,2],[71],[53],[59],[66],[61,6,14,3],[53],[59],[66],[53]],
    [[47,5],[51],[32,18,19,11],[39,11,13],[53,13,5,6],[59,5,6],[66,3],[73,4,2,1],[80,2,1],[73,1],[81],[88],[71],[79],[53],[58],[53],[43],[32,11],[41],[43],[38,11,13],[49,13,5],[54,5,6]],
    [[59,6],[53],[53],[53,6],[53],[42],[32,11],[40],[42]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.blocks (Wits:=({3,5,11,7,13,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) chunks
  · decide +kernel
  · intro idx lim
    change idx<19 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core54675 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣54675)
    (flat : (2^a+1)*(∏p∈(54675:ℕ).primeFactors,(1+p^(54675:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*54675*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(54675:ℕ).primeFactors,(1+p^(54675:ℕ).factorization p))=56888 by decide +kernel] at flat
  exact original (T:=({7,13,23,137,547}:Finset ℕ)) (F:=({3,5,7,13,23,137,547}:Finset ℕ)) (X:=8192) (d:=1215) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap19

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap20 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣3773)
    (bal : C*(∏q∈Q,(q+1))=2^t*3773*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,31,43,61}:Finset ℕ))
    (low : (10*(3773:ℚ)/32768)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(3773:ℚ)/32768) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(69,[13]),(132,[97,103,127]),(128,[103,127]),(146,[127]),(241,[193]),(285,[]),(187,[]),(156,[127]),(230,[223]),(257,[]),(189,[181]),(181,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core41503 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣41503)
    (flat : (2^a+1)*(∏p∈(41503:ℕ).primeFactors,(1+p^(41503:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*41503*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(41503:ℕ).primeFactors,(1+p^(41503:ℕ).factorization p))=41968 by decide +kernel] at flat
  exact original (T:=({3,5,31,43,61}:Finset ℕ)) (F:=({3,5,7,11,31,43,61}:Finset ℕ)) (X:=32768) (d:=3773) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap20
set_option maxRecDepth 16384 in
theorem core290521 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣290521)
    (flat : (2^a+1)*(∏p∈(290521:ℕ).primeFactors,(1+p^(290521:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*290521*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(290521:ℕ).primeFactors,(1+p^(290521:ℕ).factorization p))=293044 by decide +kernel] at flat
  exact original (T:=({3,5,31,43,61,601,1201}:Finset ℕ)) (F:=({3,5,7,11,31,43,61}:Finset ℕ)) (X:=32768) (d:=3773) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap21 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣169)
    (bal : C*(∏q∈Q,(q+1))=2^t*169*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,79,157}:Finset ℕ))
    (low : (10*(169:ℚ)/1024)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(169:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(10,[3]),(32,[11,23,31]),(59,[31,43]),(113,[43,61,103]),(128,[61,103,127]),(162,[103,127]),(202,[127]),(314,[]),(241,[]),(143,[127]),(208,[]),(173,[]),(128,[103,127]),(128,[127]),(183,[]),(155,[]),(128,[127]),(141,[]),(76,[]),(41,[31]),(70,[61]),(81,[]),(51,[47]),(59,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core54925 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣54925)
    (flat : (2^a+1)*(∏p∈(54925:ℕ).primeFactors,(1+p^(54925:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*54925*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(54925:ℕ).primeFactors,(1+p^(54925:ℕ).factorization p))=57148 by decide +kernel] at flat
  exact original (T:=({7,79,157}:Finset ℕ)) (F:=({5,7,13,79,157}:Finset ℕ)) (X:=1024) (d:=169) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap21

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap22 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣169)
    (bal : C*(∏q∈Q,(q+1))=2^t*169*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,13,17,79,157,313}:Finset ℕ))
    (low : (10*(169:ℚ)/1024)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(169:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({2,3}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(11,[7]),(24,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core950625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣950625)
    (flat : (2^a+1)*(∏p∈(950625:ℕ).primeFactors,(1+p^(950625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*950625*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(950625:ℕ).primeFactors,(1+p^(950625:ℕ).factorization p))=1064200 by decide +kernel] at flat
  exact original (T:=({17,79,157,313}:Finset ℕ)) (F:=({3,5,13,17,79,157,313}:Finset ℕ)) (X:=1024) (d:=169) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap22

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap23 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣39)
    (bal : C*(∏q∈Q,(q+1))=2^t*39*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,13,17}:Finset ℕ))
    (low : (10*(39:ℚ)/256)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(39:ℚ)/256) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({2,3}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(14,[11]),(19,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core114075 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣114075)
    (flat : (2^a+1)*(∏p∈(114075:ℕ).primeFactors,(1+p^(114075:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*114075*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(114075:ℕ).primeFactors,(1+p^(114075:ℕ).factorization p))=123760 by decide +kernel] at flat
  exact original (T:=({7,17}:Finset ℕ)) (F:=({3,5,7,13,17}:Finset ℕ)) (X:=256) (d:=39) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap23
set_option maxRecDepth 16384 in
theorem core342225 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣342225)
    (flat : (2^a+1)*(∏p∈(342225:ℕ).primeFactors,(1+p^(342225:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*342225*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(342225:ℕ).primeFactors,(1+p^(342225:ℕ).factorization p))=362440 by decide +kernel] at flat
  exact original (T:=({7,17,41}:Finset ℕ)) (F:=({3,5,7,13,17}:Finset ℕ)) (X:=256) (d:=39) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap23

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap24 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣3)
    (bal : C*(∏q∈Q,(q+1))=2^t*3*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7}:Finset ℕ))
    (low : (10*(3:ℚ)/16)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(3:ℚ)/16) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(8,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core165375 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣165375)
    (flat : (2^a+1)*(∏p∈(165375:ℕ).primeFactors,(1+p^(165375:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*165375*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(165375:ℕ).primeFactors,(1+p^(165375:ℕ).factorization p))=176400 by decide +kernel] at flat
  exact original (T:=(∅:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=16) (d:=3) (by decide) (by decide) (by decide)
    ar ord flat (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap24
set_option maxRecDepth 16384 in
theorem core496125 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣496125)
    (flat : (2^a+1)*(∏p∈(496125:ℕ).primeFactors,(1+p^(496125:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*496125*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(496125:ℕ).primeFactors,(1+p^(496125:ℕ).factorization p))=516600 by decide +kernel] at flat
  exact original (T:=({41}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=16) (d:=3) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_singleton] at h; subst q; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap24

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap25 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣315)
    (bal : C*(∏q∈Q,(q+1))=2^t*315*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,13,43}:Finset ℕ))
    (low : (10*(315:ℚ)/2048)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(315:ℚ)/2048) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(25,[17,19,23]),(22,[19]),(27,[]),(29,[23]),(32,[31]),(36,[]),(28,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core231525 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣231525)
    (flat : (2^a+1)*(∏p∈(231525:ℕ).primeFactors,(1+p^(231525:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*231525*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(231525:ℕ).primeFactors,(1+p^(231525:ℕ).factorization p))=250432 by decide +kernel] at flat
  exact original (T:=({11,13,43}:Finset ℕ)) (F:=({3,5,7,11,13,43}:Finset ℕ)) (X:=2048) (d:=315) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap25
set_option maxRecDepth 16384 in
theorem core694575 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣694575)
    (flat : (2^a+1)*(∏p∈(694575:ℕ).primeFactors,(1+p^(694575:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*694575*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(694575:ℕ).primeFactors,(1+p^(694575:ℕ).factorization p))=733408 by decide +kernel] at flat
  exact original (T:=({11,13,41,43}:Finset ℕ)) (F:=({3,5,7,11,13,43}:Finset ℕ)) (X:=2048) (d:=315) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap25

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap26 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣1089)
    (bal : C*(∏q∈Q,(q+1))=2^t*1089*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,31,61}:Finset ℕ))
    (low : (10*(1089:ℚ)/8192)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(1089:ℚ)/8192) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(33,[17,23]),(32,[]),(40,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core3267 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣3267)
    (flat : (2^a+1)*(∏p∈(3267:ℕ).primeFactors,(1+p^(3267:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*3267*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(3267:ℕ).primeFactors,(1+p^(3267:ℕ).factorization p))=3416 by decide +kernel] at flat
  exact original (T:=({5,7,31,61}:Finset ℕ)) (F:=({3,5,7,11,31,61}:Finset ℕ)) (X:=8192) (d:=1089) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap26
set_option maxRecDepth 16384 in
theorem core9801 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣9801)
    (flat : (2^a+1)*(∏p∈(9801:ℕ).primeFactors,(1+p^(9801:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*9801*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(9801:ℕ).primeFactors,(1+p^(9801:ℕ).factorization p))=10004 by decide +kernel] at flat
  exact original (T:=({5,7,31,41,61}:Finset ℕ)) (F:=({3,5,7,11,31,61}:Finset ℕ)) (X:=8192) (d:=1089) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap26
set_option maxRecDepth 16384 in
theorem core27225 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣27225)
    (flat : (2^a+1)*(∏p∈(27225:ℕ).primeFactors,(1+p^(27225:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*27225*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(27225:ℕ).primeFactors,(1+p^(27225:ℕ).factorization p))=31720 by decide +kernel] at flat
  exact original (T:=({7,13,31,61}:Finset ℕ)) (F:=({3,5,7,11,31,61}:Finset ℕ)) (X:=8192) (d:=1089) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap26

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap27 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣9261)
    (bal : C*(∏q∈Q,(q+1))=2^t*9261*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,43}:Finset ℕ))
    (low : (10*(9261:ℚ)/65536)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(9261:ℚ)/65536) : False := by
  let primes : Array ℕ := #[61,47,103,41,67,31,97,83,127,71,23,17,13,53]
  let rows : List (ℕ×List ℕ) := ([[38,12,11,10,5],[49,11,10,5,3,1],[53,10,5,3,1],[68,5,4],[104,0,4,6,2],[120,4,6,2],[128,6,2,8],[128,2,8],[128,8],[159],[141],[129,8],[164],[147],[112,2],[125],[128,8],[140],[119,6,2],[110,2],[123],[128,8],[138],[97],[113],[75],[76,3,1,0,4],[75,0,4],[85,4],[97],[84],[87,0,4],[99,4,6],[113,6,2],[104,2],[115],[124],[97],[98,6],[97],[85,4,7],[94,7],[87],[83],[84,7],[83],[48],[59],[59,5,3,1],[81,3,1,0,9],[81,1,0],[94,0],[107,2],[117],[91,7],[83],[92,0,7],[103,7,6,2],[97],[97],[111],[86],[89,9,7],[84],[83],[76],[56,1],[63],[66],[65,3,1,13,0],[63,1,0],[71,0],[78],[69],[72,0,9],[79,9],[73],[71],[53],[71,9],[71],[45],[53],[38,10,5],[45,5],[63,0],[69,4],[76],[52,3,1],[48],[57],[43,5,3],[57,3,1],[54,1],[60],[62,0],[67],[41],[49,3,1],[46],[52]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core83349 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣83349)
    (flat : (2^a+1)*(∏p∈(83349:ℕ).primeFactors,(1+p^(83349:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*83349*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(83349:ℕ).primeFactors,(1+p^(83349:ℕ).factorization p))=83936 by decide +kernel] at flat
  exact original (T:=({5,11,31,43,61}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=65536) (d:=9261) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap27
set_option maxRecDepth 16384 in
theorem core583443 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣583443)
    (flat : (2^a+1)*(∏p∈(583443:ℕ).primeFactors,(1+p^(583443:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*583443*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(583443:ℕ).primeFactors,(1+p^(583443:ℕ).factorization p))=586088 by decide +kernel] at flat
  exact original (T:=({5,11,31,43,61,601,1201}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=65536) (d:=9261) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap27
set_option maxRecDepth 16384 in
theorem core750141 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣750141)
    (flat : (2^a+1)*(∏p∈(750141:ℕ).primeFactors,(1+p^(750141:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*750141*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(750141:ℕ).primeFactors,(1+p^(750141:ℕ).factorization p))=752672 by decide +kernel] at flat
  exact original (T:=({5,11,23,43,137,547}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=65536) (d:=9261) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap27

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap28 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣675)
    (bal : C*(∏q∈Q,(q+1))=2^t*675*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7}:Finset ℕ))
    (low : (10*(675:ℚ)/4096)*(2^22/(2^22+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(675:ℚ)/4096) : False := by
  let rows : List (ℕ×List ℕ) := ([[25,11,17,19,23],[32,17,19,23,29,31],[32,19,31],[32,31],[41,37],[46,43],[51],[34],[32,23,29,31],[34,29,31],[32,31],[44,37,43],[50,43],[56],[49],[46,37,43],[51,43,47],[57,47],[63,61],[69],[56],[50,47],[55],[32,31],[37,37],[41],[40,37],[44,43],[47,47],[52],[32,29,31],[32,31],[36],[39],[29],[34],[24,19,23],[28,23],[32,31],[35],[27],[29,23,29],[32,29,31],[30],[35],[29],[28]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core16875 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣16875)
    (flat : (2^a+1)*(∏p∈(16875:ℕ).primeFactors,(1+p^(16875:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*16875*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(16875:ℕ).primeFactors,(1+p^(16875:ℕ).factorization p))=17528 by decide +kernel] at flat
  exact original (T:=({7,79,157,313}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=4096) (d:=675) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap28
set_option maxRecDepth 16384 in
theorem core30375 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣30375)
    (flat : (2^a+1)*(∏p∈(30375:ℕ).primeFactors,(1+p^(30375:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*30375*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(30375:ℕ).primeFactors,(1+p^(30375:ℕ).factorization p))=30744 by decide +kernel] at flat
  exact original (T:=({7,31,61}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=4096) (d:=675) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap28
set_option maxRecDepth 16384 in
theorem core50625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣50625)
    (flat : (2^a+1)*(∏p∈(50625:ℕ).primeFactors,(1+p^(50625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*50625*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(50625:ℕ).primeFactors,(1+p^(50625:ℕ).factorization p))=51332 by decide +kernel] at flat
  exact original (T:=({7,41,79,157,313}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=4096) (d:=675) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap28
set_option maxRecDepth 16384 in
theorem core273375 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣273375)
    (flat : (2^a+1)*(∏p∈(273375:ℕ).primeFactors,(1+p^(273375:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*273375*(∏q∈S,q)) : a<22 := by
  rw [show (∏p∈(273375:ℕ).primeFactors,(1+p^(273375:ℕ).factorization p))=275688 by decide +kernel] at flat
  exact original (T:=({7,23,137,547}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=4096) (d:=675) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap28

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap29 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣147)
    (bal : C*(∏q∈Q,(q+1))=2^t*147*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,43}:Finset ℕ))
    (low : (10*(147:ℚ)/1024)*(2^6/(2^6+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(147:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(25,[13,23]),(32,[23,31]),(32,[31]),(47,[]),(37,[]),(30,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core9261 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣9261)
    (flat : (2^a+1)*(∏p∈(9261:ℕ).primeFactors,(1+p^(9261:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*9261*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(9261:ℕ).primeFactors,(1+p^(9261:ℕ).factorization p))=9632 by decide +kernel] at flat
  exact original (T:=({5,11,43}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29
set_option maxRecDepth 16384 in
theorem core27783 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣27783)
    (flat : (2^a+1)*(∏p∈(27783:ℕ).primeFactors,(1+p^(27783:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*27783*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(27783:ℕ).primeFactors,(1+p^(27783:ℕ).factorization p))=28208 by decide +kernel] at flat
  exact original (T:=({5,11,41,43}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29
set_option maxRecDepth 16384 in
theorem core64827 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣64827)
    (flat : (2^a+1)*(∏p∈(64827:ℕ).primeFactors,(1+p^(64827:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*64827*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(64827:ℕ).primeFactors,(1+p^(64827:ℕ).factorization p))=67256 by decide +kernel] at flat
  exact original (T:=({5,11,43,601,1201}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29
set_option maxRecDepth 16384 in
theorem core77175 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣77175)
    (flat : (2^a+1)*(∏p∈(77175:ℕ).primeFactors,(1+p^(77175:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*77175*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(77175:ℕ).primeFactors,(1+p^(77175:ℕ).factorization p))=89440 by decide +kernel] at flat
  exact original (T:=({11,13,43}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29
set_option maxRecDepth 16384 in
theorem core194481 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣194481)
    (flat : (2^a+1)*(∏p∈(194481:ℕ).primeFactors,(1+p^(194481:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*194481*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(194481:ℕ).primeFactors,(1+p^(194481:ℕ).factorization p))=196964 by decide +kernel] at flat
  exact original (T:=({5,11,41,43,601,1201}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29
set_option maxRecDepth 16384 in
theorem core540225 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣540225)
    (flat : (2^a+1)*(∏p∈(540225:ℕ).primeFactors,(1+p^(540225:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*540225*(∏q∈S,q)) : a<6 := by
  rw [show (∏p∈(540225:ℕ).primeFactors,(1+p^(540225:ℕ).factorization p))=624520 by decide +kernel] at flat
  exact original (T:=({11,13,43,601,1201}:Finset ℕ)) (F:=({3,5,7,11,43}:Finset ℕ)) (X:=1024) (d:=147) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap30 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣31329)
    (bal : C*(∏q∈Q,(q+1))=2^t*31329*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,13,17,31,59,61,67,1741}:Finset ℕ))
    (low : (10*(31329:ℚ)/262144)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(31329:ℚ)/262144) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(53,[11,23,47]),(121,[23,43,47]),(192,[43,127]),(426,[127,367]),(650,[367]),(790,[733]),(885,[]),(497,[]),(295,[]),(131,[47,127]),(199,[127]),(308,[]),(187,[]),(128,[127]),(181,[]),(73,[47]),(89,[]),(61,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core845883 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣845883)
    (flat : (2^a+1)*(∏p∈(845883:ℕ).primeFactors,(1+p^(845883:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*845883*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(845883:ℕ).primeFactors,(1+p^(845883:ℕ).factorization p))=849608 by decide +kernel] at flat
  exact original (T:=({5,7,13,17,31,61,67,1741}:Finset ℕ)) (F:=({3,5,7,13,17,31,59,61,67,1741}:Finset ℕ)) (X:=262144) (d:=31329) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap30

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap31 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣39601)
    (bal : C*(∏q∈Q,(q+1))=2^t*39601*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,31,199,619,4951,9901,19801}:Finset ℕ))
    (low : (10*(39601:ℚ)/262144)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(39601:ℚ)/262144) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,37,11,2,23,13}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(13,[3]),(60,[11,23,47]),(194,[43,127]),(512,[127,397]),(1748,[397]),(2531,[]),(606,[]),(346,[]),(105,[]),(76,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core990025 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣990025)
    (flat : (2^a+1)*(∏p∈(990025:ℕ).primeFactors,(1+p^(990025:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*990025*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(990025:ℕ).primeFactors,(1+p^(990025:ℕ).factorization p))=1029652 by decide +kernel] at flat
  exact original (T:=({7,13,31,619,4951,9901,19801}:Finset ℕ)) (F:=({5,7,13,31,199,619,4951,9901,19801}:Finset ℕ)) (X:=262144) (d:=39601) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap31

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap32 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣245)
    (bal : C*(∏q∈Q,(q+1))=2^t*245*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7,11,13,43}:Finset ℕ))
    (low : (10*(245:ℚ)/2048)*(2^26/(2^26+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(245:ℚ)/2048) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,11,5,7,13,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(39,[19,31]),(58,[31,37]),(111,[37,61,97]),(128,[61,73,97,127]),(169,[73,97,127]),(237,[97,127,223]),(256,[127,193]),(511,[193,487]),(537,[487]),(622,[]),(512,[]),(328,[]),(386,[223]),(467,[]),(274,[]),(162,[127]),(274,[193]),(332,[]),(253,[223]),(286,[]),(160,[97,127]),(151,[127]),(251,[193]),(299,[]),(238,[223]),(266,[]),(128,[127]),(176,[]),(180,[]),(128,[97,127]),(128,[127]),(143,[]),(152,[151]),(168,[]),(97,[]),(78,[73]),(94,[]),(65,[61]),(75,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core8575 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣8575)
    (flat : (2^a+1)*(∏p∈(8575:ℕ).primeFactors,(1+p^(8575:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*8575*(∏q∈S,q)) : a<26 := by
  rw [show (∏p∈(8575:ℕ).primeFactors,(1+p^(8575:ℕ).factorization p))=8944 by decide +kernel] at flat
  exact original (T:=({3,11,13,43}:Finset ℕ)) (F:=({3,5,7,11,13,43}:Finset ℕ)) (X:=2048) (d:=245) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap32
set_option maxRecDepth 16384 in
theorem core60025 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣60025)
    (flat : (2^a+1)*(∏p∈(60025:ℕ).primeFactors,(1+p^(60025:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*60025*(∏q∈S,q)) : a<26 := by
  rw [show (∏p∈(60025:ℕ).primeFactors,(1+p^(60025:ℕ).factorization p))=62452 by decide +kernel] at flat
  exact original (T:=({3,11,13,43,601,1201}:Finset ℕ)) (F:=({3,5,7,11,13,43}:Finset ℕ)) (X:=2048) (d:=245) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap32

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap33 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣19321)
    (bal : C*(∏q∈Q,(q+1))=2^t*19321*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,19,139,151,4831,9661}:Finset ℕ))
    (low : (10*(19321:ℚ)/131072)*(2^34/(2^34+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(19321:ℚ)/131072) : False := by
  let primes : Array ℕ := #[17791,277,127,4447,8893,8191,16381,367,487,1951,15607,733,71143,131071,61,1471,71167,31,47,142327,203773,3,11,23,15493,524287,713941,8863,11743,991,191]
  let rows : List (ℕ×List ℕ) := ([[14,21],[79,22,23,17,18],[512,2,1],[1986,1],[5249,3],[6157],[726],[128,17,2],[397,14,2,1,7],[963,2,1,7,8],[6368,15,9,3],[8579,9,3,5],[15309,3,5],[23343,5,4,10,0],[32768,4,10,6,0],[45706,10,6,0],[60461,6,0],[87317,0,12,16],[131072,12,13],[142290,13],[182516,19],[200920],[154250,19],[167193],[97265,16],[109766],[97261],[84347,12],[93594],[59553,0],[82590,12],[91436],[58157],[38596,6,0],[48025,0],[61963],[47113],[38224,0],[46559],[37644],[31650,10,0],[32768,0],[37830],[32768],[27448,0],[32455],[26868],[22592,10,6,0],[25691,6,0],[29553,0],[32768],[29206],[25526,0],[28992],[25266],[10629,5,4],[14657,4],[16990,24,6],[15583],[18598,0],[20372],[12072],[11499],[8192,3,5],[9026,5,4],[12172,4],[13739],[10045],[9912],[7432],[1699,7,8,15],[2590,8,11,9],[7710,11,3],[228870,16,13,20],[382719,13],[569308,25],[766389,26],[713941],[365965,20],[356863],[203773],[8192,5],[10358,27,4],[11728,4],[13509,28],[15265],[11723],[4636,9,3],[6594,3],[8094],[5331],[3105],[2129,15],[2599],[1985,9],[2048],[1431,8,11],[2048,11],[2441],[1892],[1278],[598,1,7],[762,7],[961,11],[1106,29],[1245],[714],[484,7],[512],[459],[182],[128,18,14,2],[192,14,2],[315,2,1],[512,1,8],[545,8],[613],[512],[367],[296,1],[331],[173,2],[259,30],[300,1],[336],[183],[108]] : List (List ℕ)).map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!)))
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,5,11,23,17,103,181,19,13,31,37,47,317,2,149}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  decide +kernel
set_option maxRecDepth 16384 in
theorem core483025 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣483025)
    (flat : (2^a+1)*(∏p∈(483025:ℕ).primeFactors,(1+p^(483025:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*483025*(∏q∈S,q)) : a<34 := by
  rw [show (∏p∈(483025:ℕ).primeFactors,(1+p^(483025:ℕ).factorization p))=502372 by decide +kernel] at flat
  exact original (T:=({7,13,19,151,4831,9661}:Finset ℕ)) (F:=({5,7,13,19,139,151,4831,9661}:Finset ℕ)) (X:=131072) (d:=19321) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap33

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap34 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣605)
    (bal : C*(∏q∈Q,(q+1))=2^t*605*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,11,31,61}:Finset ℕ))
    (low : (10*(605:ℚ)/4096)*(2^30/(2^30+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(605:ℚ)/4096) : False := by
  let primes : Array ℕ := #[8191,16381,524287,1048573,131071,127,4194271,241,1236727,967,367,1933,151,191,30271,131,262111,1213,383,607,1471,154591,2473453,263,157,733,5503,6143,9343,720763,524221,33703,79,24571,8443,43,47,4831,9661,16777183,2096893,28387,109,313,1048447,1627,12721,751,523,257,33554167,4127,56767,3253,6361,1033,6007,18541,98047,227,19,23,59,113,1747,9613,11131,1776967,94207,493567,31588351,9157,18313,2063,2111,3181,7103,624271,1816063,528127,8447,761,1523,185371,269623,74167,6091,443,770047,3079627,56773,454183,3874111,46137211,229,631,2503,3,29,37,3343,4597,6991,55903,27967,67108351,292573,445537,73,887,1031,2441,2837,3547,25447,9767,1451,2903,70663,1531,1051,106303,33548287,738197503,439]
  let chunks : List (List (ℕ×List ℕ)) := ([[[21,97,60],[102,60,61,98,35,36,62,32],[178,61,99,35,36,63,5,15,12],[1136,5,12,7,10,19,9],[17311,64,100,101,102,0,65,66],[107977,103],[131072,4],[152117],[28718,0],[44411,1],[60929],[16660,0],[32768,1],[32768],[18407,0],[31994,1],[32768],[26340,65,66,1],[22756,1],[27537],[21873,1],[26255],[30415,104],[27967]],
    [[12668],[12300],[5177,9,20,37],[8192,20,11,37,0],[34158,0],[131072,1,4],[571640,4,2],[1570993,2],[2169615,3,67],[2621656,67],[2490968],[2097152],[827303],[158433],[22274,37,0],[45779,0,38],[305874,68,4,21,16],[514811,4,21,16],[819550,21,16,2],[1744236,16,2,44,8],[3343494,30,2,8],[8388608,8,6],[18418631,22,6],[48616679]],
    [[32839850],[8983970],[8877354,3,8,6],[30144874,6],[52930489,50],[60941585],[22092586,22,6,39],[58271984,39],[82008607,105],[91306947],[33554432,39,50],[38437059,50],[42493498],[35087627],[24815749],[10778439],[4582326,22,6],[5624281,6],[6495259],[5144357],[2449628,44,3,8],[3041893,3,8,40],[4011720,8,40],[5497904,40,22,6]],
    [[7035012,22,6],[8388608,6],[9014006],[8178099],[6747801,6],[7792528],[6172111],[4772625,6],[5272595],[3826132,40,22],[4512244,22,6],[5321183,6],[5950264],[4956609],[4392333,6],[4812294],[3460192],[3041805,8],[3825993,22],[4392149,6],[4812073],[2933901,22],[3255717],[2092323,8]],
    [[2097152,40],[2189727],[2030629],[1192370,30,2],[1543432,2],[2125925,3],[2558130],[1852050,3],[2097152],[1165674,44,3],[1284702,3],[1430784],[1284687],[598687,16,2],[837923,30,2],[1047144,2],[1744446,3,8],[2092574,8],[2097152],[2030913],[1308889,3,8],[1495575,8],[1701314],[1463811]],
    [[872963],[524288,30,2],[567035,2],[819596],[708781],[524288,21,16,2],[611695,16,2],[797903,30,2],[941153,2],[1376475,3,8],[1545546,8],[1725214],[1517194],[1129358,3],[1240716,8],[1353905],[830986],[526274,30,2],[585003,2],[790172],[701994],[573907],[406383,16],[504073]],
    [[358112],[134142,68,4],[175882,4],[302065],[215638],[37044,1],[51640],[10353,0,38],[17486,38,1],[22599,1],[27307],[20178],[12603],[12040],[8192,37,0],[8569,0],[12323,38],[14124],[9819],[5977],[2048,10,19,20,64],[4673,19,25],[2001390,106,107,69,2],[6126921]],
    [[2190196,69,2],[33554432],[32052716,39,70],[33554432,70],[36813236],[33554432],[2934365,2],[19723561,39],[23121286],[3697797,3],[6612806],[30670,0,71],[56249,71,1],[131072,72,4],[6298683,44],[22471074],[187956],[98545],[32768,72],[39802],[2544,17,20],[3909,20],[7013],[3573]],
    [[2048],[1747],[1850,19,25,9],[2117,25,9,17],[3312,9,17],[4342,17,11],[8192,11,0],[19019,0],[32768,1],[39795],[11259],[6938],[5027],[2186,17,11],[3123,11],[4274],[2693],[2708],[2048,9],[2048,11],[2390],[1823],[1482,9,17,20],[1375,17]],
    [[1694,20],[2048,11],[2048],[1749,20],[2048],[1695],[998],[432,35,36,108,5,15,13,7,23,18],[7634,109,110,45,73,74,111,112,75,51,26,27,76],[30623,113,26,0,14],[1438374,2,77],[2397427,77,3,78],[3458126,3],[7678846],[3356783,78],[4365400],[2871223],[1556718],[72377,52],[91907],[56131,1,14],[98184,14,52],[123851,52],[131072,4]],
    [[198183],[125266],[54800],[30271],[16986,0],[32768,1],[33504],[8472,73,53,51,26,27,0],[17886,53,0],[624363,4,2,79],[33554432],[1333575,79,3],[2097152,3],[2201907],[1692282],[886318],[35246,1],[54952],[14967,51,26,27,0],[25219,0],[57031,1],[131072,4],[148978],[27374,27,0]],
    [[47968,0,33],[396540,4,16],[593942,16,2],[767962,30,2],[899775,2],[1303420,3],[1454039],[1079706,3],[1181049],[803788],[489017],[71100],[48257,1],[76382],[25198,0,33],[43311,1,33],[64691,33],[96422],[55551],[30392],[28693,1],[32768],[8585,0],[17447,1]],
    [[21213],[11395,27,0],[16494,0],[32768,1,33],[32768,33],[38346],[32768],[19779,1],[23295],[11000,0],[18895,1],[22078],[13648],[8192,0],[11174],[8192,75,26,0],[8192,54,0],[10594,0,34],[23483,34,46,1],[32768,46,1],[47195,1],[90787],[41467],[32768,1]],
    [[32768],[30855],[15436,46],[22156],[14539,34],[20390,1],[25727,114],[30940],[8991,0,34],[14671,34],[18741,1],[21868],[10930],[11004,34],[13146],[6266,26],[8192,0],[9847],[5751],[8179,27,54],[8192,54,0],[8716,0],[14127,46],[16403,1]],
    [[18750],[11057],[8192,0],[10973,80],[9825],[7447],[8192,27,76,0],[8192,0],[11681],[8192,0],[9111],[9815,80,115],[8884],[9767],[8192,0],[9636],[7103],[2681,47,9,55,45],[4839,9,45],[8192,11,56,0],[15901,56,0],[28452,0],[50802,1],[82962]],
    [[31341,1],[32768],[8241,0],[13202],[10357],[5775,53],[8192,56,0],[8192,0],[11146],[9048],[3077,11],[4187],[2976,45],[2853],[2533],[858,5,15,13,7,23,18],[3863,18,81,9,116,82,74,117],[32768,0,28,57],[59286,28,1,57,31],[125808,1,31,58],[232983,31,58,4,83],[457971,4,84],[648734,84,2],[811431,2,29]],
    [[1086843,29,3],[1044030],[1173742],[746198],[843871,29],[789328],[524288,2],[585059],[290509,4],[415710],[319078,83],[259863],[185371],[131072,4],[159468],[131072,4],[147802],[84887,57,31,118,85],[114374,31,58],[131072,4],[148591],[129478],[89530,85],[81457]],
    [[70663],[78197],[67351,31],[67337],[57891],[45986,31],[42601],[32768],[6273,9],[11615,11,0,28],[88151],[20279,28,1],[27828,1],[32768],[23991],[14650],[5145,82,11],[6677,11,86],[9144,86,0],[12194,0,28],[21624,28,1],[30425,1],[32768],[25897]],
    [[15584],[14978,28],[18731,1],[21855],[8169],[7709,27],[8192,0],[9731,28],[10862],[3159],[4141],[3783],[2903],[2123,48],[6543],[1947,7,9],[5613],[1951,11],[2048],[1156,18],[2048,119],[2048],[1084,120],[1309]],
    [[1190,9],[1055],[663,15,13,7,23,18,87],[1069,48],[1434],[1013,7,9],[1396],[967],[731,18,87],[959],[690],[708],[801],[624],[512],[512,7],[512],[418,18],[510],[408],[503],[361,36,63,5,15,12,13,59,49,23],[1439,12,19,47,55],[23750,37,26,0]],
    [[40294,26,0,38,14],[235257,4,21],[379133,21],[502328],[290521],[130781,1,14],[306883,14,4,21],[2081761,2,88],[3323987,88,3,89],[5848589,3],[9762206],[4866751,89],[4624159],[3079627],[2211677],[480841,21],[526797,2],[670761],[382892],[132023,4],[188799,21],[215065],[84177,14],[96769]],
    [[36253],[35744,0,41],[98294,1,41],[172837,41,121,4],[353491,90,4],[859369,4,91,2,29],[3632906,91,2,29],[12208742,92,6],[14261228,6],[24803040],[17221640],[10776946,3,92,6],[52894502,6,122,93],[1276458460,123],[1491357590],[60895500,93],[57017608],[48734796],[11690925,6],[16208929],[13713227],[5859948,6],[7099881],[1125587,2,29]],
    [[1923058,29,3],[2097152,3],[2097152],[2097152],[1048954],[1351022,29,3],[1330144,3],[1580806],[1550838],[757410],[524288,2],[690202],[165115,4],[244968],[238907],[120284,90],[131072,4],[171138],[32768],[35281,1,41,14],[44966,41,14],[42743,14],[38928],[42248]],
    [[32768,14],[32768],[32768],[2043,47,55,17],[2171,17],[2796],[2035,17],[2048],[2048],[1891],[1306],[448,5],[803],[533,15,12,13,59,49,23,18],[717,12,48,19],[1752,48],[2130],[865,19],[1051],[841],[822,13,49,23,18,81],[1439],[966],[955]],
    [[1046],[761],[738,19],[840],[557],[538],[535],[619,19],[689],[411,12],[512],[512,13,49,23,18],[541],[512],[509],[512],[472],[337],[328],[326],[332,5,12,7],[512,12,7],[709,7],[803,47]],
    [[927],[512],[457,7],[448],[300],[165,5],[281,7],[246],[268,15,12,13,59,7,23],[269,12],[346],[326,13,7,23],[392,7],[375],[301],[297],[312,7],[286],[243,7],[241],[241],[263],[160,12],[194]],
    [[208,13],[240],[149,35,32,42,5],[259,32,42,5,94],[436,5,24,10],[670,24,10,95],[1166,43,10],[1856,10,20],[2655,25,96],[4159,96],[4988],[2969],[2048],[1708,25],[2048],[820,95,25],[942,25],[1080],[923],[750],[512,43,10],[605,10],[762,25],[875]],
    [[584],[512],[276,5],[512,10],[512],[433,94,10],[427],[491,124],[442],[229],[194,5,24],[299,24,7],[369,7,43,10],[348,43],[404,10],[468],[418,10],[471],[410],[273],[229],[134,5],[217],[217]],
    [[128,35,5],[152,5],[252],[147],[128,36,62,32,42,5],[153,32,42,5],[201,5,24],[313,24],[390,43],[445],[239],[139,5],[226],[225],[128,5],[164],[132,5,15],[189,15,24],[176,24],[205],[215,13],[241],[131],[128,5]],
    [[142],[153,15],[138],[128,32,42,5],[128,5],[182,24],[206],[124],[148],[98],[122],[25]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.segment_by (OMA.MultiPrimePrefix.divisor_reject ({3,5,7,11,13,19,23,17,31,41,29,47,181,53,641,43,71,229,233,151,37,73,137,127,139,101,59,761,743,83,157,1621,97,173,1447,149,271,61,113,167,109,211,227,2,103,1103,659,1231,607,619,977,2423,1381,457}:Finset ℕ)) (by decide) pr bal off low high
    (show ∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 from ⟨_,List.mem_singleton_self _,initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)⟩)
    (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro idx lim
    change idx<30 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core3025 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣3025)
    (flat : (2^a+1)*(∏p∈(3025:ℕ).primeFactors,(1+p^(3025:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*3025*(∏q∈S,q)) : a<30 := by
  rw [show (∏p∈(3025:ℕ).primeFactors,(1+p^(3025:ℕ).factorization p))=3172 by decide +kernel] at flat
  exact original (T:=({7,13,31,61}:Finset ℕ)) (F:=({5,7,11,31,61}:Finset ℕ)) (X:=4096) (d:=605) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap34
set_option maxRecDepth 16384 in
theorem core136125 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣136125)
    (flat : (2^a+1)*(∏p∈(136125:ℕ).primeFactors,(1+p^(136125:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*136125*(∏q∈S,q)) : a<30 := by
  rw [show (∏p∈(136125:ℕ).primeFactors,(1+p^(136125:ℕ).factorization p))=153720 by decide +kernel] at flat
  exact original (T:=({7,31,61}:Finset ℕ)) (F:=({5,7,11,31,61}:Finset ℕ)) (X:=4096) (d:=605) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap34

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap35 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣4805)
    (bal : C*(∏q∈Q,(q+1))=2^t*4805*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,19,31,37,79,157,313}:Finset ℕ))
    (low : (10*(4805:ℚ)/32768)*(2^50/(2^50+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(4805:ℚ)/32768) : False := by
  let primes : Array ℕ := #[524287,1048573,131071,16777183,4194271,720763,16123903,629857,349183,2096893,253951,1048447,5586943,11173711,63487,524221,5722111,2539519,5766463,2147483647,507901,262111,46131667,33554167,10158079,42283,81919,10077439,10738771,8126431,127,10485751,89391103,16248823,123007,1310719,5079037,2621119,1385647,21477541,46137211,1802239,10403839,20316151,88681471,260046847,65003713,32505793,20479,16121887,10158073,338263,3464119,92274421,61,40639,83885839,79357,991,39679,4261412863,55425919,167751679,16252861,23065723,20806663,3936223,317431,8191,10159,19219,3576319,32251903,10155517,3604039,676411,54559,62983,20968879,1732057,230686591,162529183,6928237,229,2792767,9838159,10076179,44684287,32243773,112621,62971903,245983,2770579423,866029,872959,901009,32505727,41937919,5675614207,162528637,26846929,92263291,738197503,1476212671,2837806927,8126401,16252801,64502791,634861,327619,1753,3,11,23,29,47,59,439,619,3967,5119,7039,7687,7873,1745479,2031103,5077759,3490957,56311,15373,3382279,124959871,6764557,3904741,86580607,8522760703,81264319,21472214527,343555432447,1374221729791,10993773838303,671006719,110851837,221703673,6983671,167771677,1476392191,738196051,184526581,16381,43297663,1073733343,2539423,877,1237,1279,367,487]
  let chunks : List (List (ℕ×List ℕ)) := ([[[22,111],[113,112,113,114,115,116,54],[1207,30,117,118,58],[43443,119,120,121,122,123,68,69,70,48,59,55,25],[10617973,35,124,41,125,17,84,71,126,12,16,85,86,24,42],[40664474,12,16,31,49,72],[119534727,49],[276976497],[112431812],[66424266,49,72,87],[90375142,88,32],[134217728,32],[129535410],[89391103],[66922383,87],[61752385],[62417998],[43504878,88],[52330786],[37225062],[16264970,127],[40135979,72],[33759295],[20675350,49]],
    [[18466839],[22249109,17,71,12,16,24,42,33],[65180463,33,43],[130733378,43],[278404828],[108822448],[33554432,33],[34216997],[29578419,42,33],[33554432,33],[33554432],[33554432],[29123151,24,33],[33554432,33],[33554432],[33554432],[22791217,33],[27636764],[22641220,33],[27416515],[25778957],[14597898,84,36,16],[31586200,36,43],[99793909]],
    [[33554432],[22783167,16,50,49],[33554432,50],[41382980],[31659023,49],[31468791],[20753421],[16074437],[13704928,24,42],[12363796],[12304833],[9060949],[10740243,12,16,73],[10603078,73],[12836840],[10524442,73],[12721760],[12376362],[10487531,86,42],[10076179],[10403839],[10429721,85,24],[9838159],[10158079]],
    [[9838159],[10076179],[10158079],[10403839],[192214,25,14,34,2],[211450,2],[385614,51],[449695],[275678,2,10],[418923,10,8],[485690],[387882],[309248],[182250,2],[275737],[270295,10],[296602],[90770,128,14],[113674,14,89],[131072,89,2],[131072,2],[180887],[155855],[130087,34]],
    [[123007],[110522],[79913,68,69,129,48,55],[12039125,35,41,37,130,71,74,16,18,42],[74216652,31,90],[178135793,90,131],[248404922],[166201371],[84132201],[29010739],[17813056,16],[21870024],[11215655,132],[15498380],[10889133],[10846797],[12197642],[12172695,42],[10693467],[10891663],[318376,2,91],[524288,91,0],[699148,0],[1048751,1]],
    [[1165301],[735269],[405944],[153173,48,55,26,2],[1040181,2,0,75],[8388608,75,133,4,16],[651912124,134],[4521306651,19,92,60],[7670248558,92,60],[8589934592,60,135],[10308492960],[8589934592],[8589934592],[5679943671,60],[6815466961],[5212622729],[8388608,4],[8809290],[8589360,16],[8388608],[8336200],[1729022,75,1],[1858206,1],[2097152]],
    [[2070418],[965783],[217218,2],[400146],[199892,2],[308717],[224219],[131072,2],[164428],[79468],[77533,68,48,59,76,77,14],[2750740,10,21,8,0,93,94,95,11,35,38,41,17,37],[201344116,96,97,61,136,44,62],[529033210,97,61,44,62],[14330238741,19,98],[63258150770,98,137],[2369090484177,138,139],[11082170062245,140],[12679902022288],[3019849415462],[89677588946],[15704023963],[1187823314],[676988258,62,141]],
    [[1024616098],[671006719],[536870912],[309819993,44],[412509129],[189728636,142],[265450742,143],[331628423],[214128804,44,99],[230022737,99],[301029277],[256345112],[208388136,62],[185021240],[183045326],[64312026,27,24,28,6,78,100,61],[134217728,32],[133115722],[134217728,6,44],[536870912],[131085087],[96197947,78,39],[134217728],[184190689]],
    [[106983688,78,32],[134217728,32],[134217728],[97222596],[74209992],[33828439],[55425919],[8388608,11,35,37],[52271447,27,6],[111491688],[87885524],[28897198,31,6],[33554432,6],[42892809],[33554432],[9114845],[6944302,93,94,95,11,1,35,38,41,17,37,52,74,12,18],[9506140,79],[30278558,3],[33554432],[9403711,144],[11306832],[9025370,1],[483888620,45]],
    [[536870912],[11511175,1,35,38,41,9,17,52,12,27,24,28],[77000110,27,24,28,6,100,22,40,61,46],[136284001,22,40,46,32],[154741568],[154733772,46,53],[165207473,53],[235472058],[195769103],[137948996],[134217728],[134836427,6,22,40,44],[612176219],[152419124],[152411561,53],[192066606],[134217728],[127544081,39,56],[242962033,56],[285632782,145],[398790053],[118104542],[127898755,22,40,46,56,32],[134217728,56]],
    [[132832629],[134217728,46,53],[134217728,53],[134217728],[134217728],[127485203,56],[120265463],[122095278,32],[113127845],[121010559],[50592043],[74534060],[74532613,46],[67348164],[58054380],[71194547],[34623963,12,31,28,6,3,47],[59668707,31,6,3],[134217728,6,3],[370801429],[340326205],[94721803,3],[159409900],[92603503]],
    [[47768178,28,6,3,47,22],[50603207,3,39],[81228179,39],[134217728],[71727981],[63427110,3,47,22],[92600603,22,46,32],[92668353],[87561800],[89391103],[63119438,22],[58499751],[59695625],[62627699,22],[58847267],[45361858],[46131667],[33554432,3,39],[41267852,39],[54312688],[38666024],[42170212,3,47],[53343695,22],[49193421]],
    [[39401521],[41815341],[33554432],[31173914,17,24,3],[536870912],[33554432,3],[34814746],[33554432],[20508611,9,6,3],[128601862,6,3,47],[307659580,47,80,45],[1348921911,80],[3026274544,19],[4591678131],[355005577,45],[411131626],[348942749],[286381816,80,45],[326973348,45],[373998550],[321823248],[134217728],[23497325,3],[27324226]],
    [[23364742],[21217558,17,52,12,27,24,28,6,3],[41867403,36,6,3,43],[170284033,6,3,44,101,81],[5143025927,102,103,146,19,104],[11741718533,19],[31087857384],[6314270083,19],[9405173127],[6313859605,19],[9404444572],[8115130194,104],[8589934592],[5025138756],[2293924380,147,102,103,19],[2662506122,19],[3938517164],[3328129701,19],[4726215637],[2172772079,19],[3109190589],[3081917109],[168601724,81],[193721682]],
    [[167060423,81],[191689658,148],[220295549],[190212896],[56551624,3,43],[85306165,43],[134217728,101],[134217728],[78365201],[55789704,43],[76909694],[52735000],[28891745,82,3],[40077333,3,47],[57139052],[35534427],[33554432],[25867827,27,6,3],[27840705,3],[33554432],[30810860,3],[33554432],[30583299],[21443684,3]],
    [[24586152],[21407522,6,3],[24684908,3],[28943471],[24538626],[16933051,3],[19377777],[23830819,3],[27030384],[23717075],[15415684,36],[22133574,50,6,3],[28299875,6,3],[33554432,3],[33554432],[33554432],[25655328,3],[30286709],[25497355],[10613013,82],[13126487],[11581091,27],[10467848],[10601827]],
    [[10592980],[10738771],[11509910,35,38,41,17,37,52,74,12,18,27,24,28],[34612517,12,18,31,28,6],[59627929,31,6],[134217728,6],[369232273],[94619084],[57710439,31,6],[128350976,6],[306227572,45],[347101800],[89880244],[47746394,28,6,40],[50566548,39],[71654349],[63388710,40],[59653883],[46137211],[33554432,39],[38644617],[42153234],[31162780,17,37,24],[536870912]],
    [[344852804,45],[413375967],[33554432],[20503791,6],[23490999],[15412961,36,18],[22127961,18,50,6],[28725272,50,6],[33554432,6],[43221736],[33554432],[28290699,6],[33554432],[25647786],[16828356,6],[19353198],[15127140,12,28],[16594936,6],[19045122],[10738771],[10611399,82],[13124019],[10455966],[11579554,27]],
    [[10466278],[11505317,27,24],[10390531],[10379911],[10600538],[10591694],[10738771],[9729861,38,12,18],[19545280,31,3],[24023160,3],[28037891],[22122537],[9484715],[9434851],[8388608,17,37],[9082684,36],[11697459,50],[13664344],[8958007],[8388608],[7494790,36,18],[8388608,18],[8299134],[6891540]],
    [[7426557,12],[6852070],[5558019],[5515077],[6455583],[6432445],[2418682,11,79],[3929532,79,9],[6318772,9],[8388608],[5714266],[3152349],[2409777,11],[3906082,9],[5664812],[2375749],[3729125,35,38,41,9,17,52],[5211985,38,9],[6683539,9],[8388608],[6935972,12],[6335278],[4081820,9,17],[5394418,17]],
    [[5508432,36],[6723808],[3831087],[3761645,9],[4848974],[4535767,17,52],[4417636],[3464119],[3496780],[3464119],[3481354,38],[3719612],[2745649,17,37],[2539519],[2621119],[2596964],[2539519],[2621119],[131072,77,14,2],[143776,14,2],[200547,2],[309966],[208278],[143451,2]],
    [[207733],[156520],[76943,77],[96614,57],[121208],[54559],[91633,14,26],[111804,26],[131072,2],[145172],[106528],[91501,26],[106349],[110996,69,149,70,48,59,55,25,76,14,26],[372451,25,14,34,2,10,21,8],[800973,2,21,51,0],[8388608,11,4],[32156496,4],[103334970,23],[134217728],[8388608],[1632333,51,15,0],[3347595,15,0],[33554432]],
    [[36321130,3],[49796858,150],[58157806],[2111921,0],[8388608,1],[32230738],[2815656,1],[4238232],[1323155,0,11],[2162074,11,1],[2912947,1,9],[4462583,9],[6080008],[3525061],[2912825],[1675591],[1432783,11,1],[1727955,1],[2097152,9],[2097152],[1727912],[649788,2,10,21,8,0,7],[1546348,10,21,8,0,7,11],[2451307,21,20,0,11]],
    [[8899440,4,29],[10811016,29],[12158994,13],[11173711],[9793167],[4100514,0,11],[10875193,11,1,4,18],[34947789,4,13,3],[86325345,13,3,23,22],[134217728,3,23],[402138877,23],[2274204797,151,19],[2761642805,19],[3608639510],[2910053353],[201198336],[134217728,23,22],[156365778,22],[176843587],[134217728],[105760462,22],[108403505],[85409201],[38572581,3]],
    [[47714276],[41056582],[34937793,4,18,13],[86264382,18,13,23,40],[1220749903],[134217728,23],[200812451],[105668973,40],[108288840,53],[120027002],[85338006],[52794666],[38558376],[13347150,18,13],[13706507],[12507592],[10772795],[6083121,9,4],[8022593,4],[8388608],[6919412],[4685411,11,1,4],[6882289,1,9,4],[10379971,9,4,29]],
    [[16057707,4,29,13],[22101712,29,13],[27430550,13,63],[28511413,63],[33393028],[31190666],[22061284],[18696574,13,63],[18200998,63],[20074380],[20370373],[15338213],[12608853,29,13],[14180435,13],[13366304],[11755080],[11422080,13],[11173711],[8388608,4,29],[8821056,29],[9562473],[8388608],[7796027],[6881901,4,18]],
    [[7795529,18],[7396064],[6448475],[5091691],[3044482,9],[3463542],[2391421,8,15,0,7],[4642279,15,0,4],[19427100,4],[33554432,23],[33554432],[23301649,4,3],[34922316,3,23],[42251280,23],[47204601],[38238814],[26351604],[5220041],[3858090,0,7],[9515924,1,4,12,105],[27050966,4,12,105,13,64],[40441810,12,13,64,23],[71775636,23],[87345720]],
    [[46750706,23],[52891849],[39627237,23],[43952910],[44251447],[33554432],[30419339,13,106,64],[32787948,106],[33554432],[33554432,64],[33554432],[28479357],[28034383],[25306461],[11356283,12,13],[11387263],[11173711],[9286277],[8901005],[6567338,4],[7786546],[4500758,7,1,4],[7879563,1,4],[14328847,4,13]],
    [[20031682,13],[19624957],[13369419],[8388608],[6490764,4,12],[7297403,12],[6898526],[6066972],[4874368],[2915216],[2042317,0,11],[2954258,11,1],[3860827,1,9],[5569825,9,4],[7153202,4],[8338255],[6262898],[4560575,4],[5014990],[3860684],[2097152,9],[2203324],[2097152,7,11,1],[2247992,11,1]],
    [[2737036,1,9],[3497901,9],[4062655],[3071088],[2736964],[2344287,1,9],[2789795,9],[3082754],[2547738],[2344242],[1620073,11],[1916160],[1763039],[873219,21,20,0],[1309464,20,15,0],[1764344,15,0],[2097152,0],[4101477,1],[6084888],[2482742,1],[3093032],[1745467,0],[2451651,1],[3044925]],
    [[2094473,1],[2097152],[1054519,0,11],[1584023,11,1],[1812180,1],[2097152,9],[2097152],[1812149],[1172442],[1257264,11,1],[1396852,1],[1571284],[1396834],[863970,8,15,0,7],[918416,15,0],[1175941,0],[2042604,1],[2097152],[1469875,1],[1709511],[1034460,0,7],[1546485,7,1],[1620254,1],[1916370]],
    [[1763187],[990194],[1241321,7,1],[1237706,1],[1403354],[1377182],[801057],[638681,0],[941755],[890057,7],[840716],[629857],[427359,2,21],[650121,21,0],[864559,15,0],[1035303,0],[1548056,1],[1765230],[1242333,1],[1378428],[890577],[524288,15,0],[524288,0],[650150]],
    [[578414],[524288,10,21,8,0],[613071,21,8,20,0],[761498,8,20,15,0,7],[775519,20,15,0],[915272,15,0],[1108878,0],[1687580,1],[1948970],[1330618,1],[1487969],[910166,0],[1321636,1],[1476745],[1092175,1],[1195985],[870225,15,0,7],[1009936,0,7],[1403566,7,1],[1430797,1],[1614366],[1551948],[971413],[1178234,7,1]],
    [[1165668,1],[1284680],[1281053],[819546],[866374,0,7],[1172188,7,1],[1158769,1],[1276305],[1273908],[815450],[1010752,7],[978521],[705679],[598453,20,0],[678386,0],[935051],[810679],[681636,0,7],[891870,7],[850479],[629857],[792472,7],[746335],[609256,8,15,0]],
    [[594094,15,0],[670028,0,7],[921842,7],[874909],[629857],[804020,7],[749775],[674590,0,7],[881543,7],[839538],[629857],[787011,7],[740688],[524288,0],[640336,7],[629857],[648028,7],[629857],[436463,21,8],[523662,8,20],[492840],[524288,15,0],[524288,0],[681663,7]],
    [[629857],[615019],[399050],[434140,8],[396625],[349183],[186815,70,48,59,55,25,76,14,26,34,2],[524288,2,0],[1127849,0,5],[1724365,5,1],[1794795,1],[2097152],[1998199],[1069660],[685471],[609229,14,34,2,10,8,0],[2391017,10,8,0,5],[8893855,5,16,29],[219069467,65,96,107],[2832074359,19],[4238862800],[536870912,107],[2147483648,19],[2407529724]],
    [[265389118],[8514366,29],[9510854],[9786404],[4640455,0],[23263398,3,65],[26302694,65],[24499865],[21378016],[4499533,5,1],[6960489,1],[11554446],[6488217,12,16],[6064376],[6051446],[2753784],[864495,2,0,5],[2394776,0,5],[4510953,5,1,66,4],[6992438,1,66,4],[11642752,66,4],[15451302,4],[22296000,65],[20806663]],
    [[15146471],[8207434,4],[8388608],[8120622],[6511989,66,4,16],[7384628,4,16],[8388608,16],[8093621],[6972409],[7324243,16],[6909658],[6075580],[4913131,4],[5361753],[4886329],[2759771],[1242224,5,1],[1208799,1],[1366307],[1378294],[785853],[1160131,10,8,0,5],[1722050,8,20,0,5],[2097152,20,0]],
    [[2745981,0],[5684878,1,4],[8388608,4],[9098012],[6294247],[3159159,1],[4025438],[2097152,0,5],[3003851,5,1],[3554130,1],[4689484,4],[5096501],[3658966],[2097152],[2193168,5,1],[2369683,1],[2825835],[2522981],[1779774],[1303812,0],[1918746,1],[2097152],[1574764,5,1],[1595835,1]],
    [[1790473],[1737888],[1123576],[761457,8,20,0,5],[775468,20,0],[915201,0],[1330494,1],[1487812],[1092091,1],[1195884],[870172,0,5],[1178151,5,1],[1143335,1],[1257606],[1280954],[806259],[1010691,5],[962734],[720763],[594064,0],[803974],[786974,5],[731607],[256195,14,57,2,10]],
    [[429522,57,2,67],[667910,2,0],[1634286,0,5],[2151135,5,1],[2343395,1],[2879701,152],[3180232],[2520471],[1679193],[918504,5],[856362],[601689,67,0],[714559,0,108],[940467,108,5],[1051756,5,1],[1006403],[1132925],[888968],[788518,5],[723013],[776204,5],[720763],[496736],[378335,2,10,8]],
    [[524288,10,8,0],[626435,20,0],[698197,0],[916243,5],[863783],[811657,5],[756561],[524288,0],[654929],[660800],[444565],[349183],[382124,10,67,8],[436909,67],[493515],[424732,8],[393867],[350391],[284940],[252346,25,14,34,2],[375510,2,51],[632890,51,0],[826092,0],[1285875,1]],
    [[1465602],[931699],[460758],[418812,2,10,8],[584249,10,8,0],[722830,20,0,5],[820090,0,5],[1100180,5,1],[1058409,1],[1155613],[1189312],[754995],[952765,5],[901804],[720763],[565760,0],[761035],[751402,5],[720763],[501522],[380713],[253980,2],[418951],[375015,10,8]],
    [[427640,8],[396870],[349183],[197118,26,2],[281911,2],[481966,51],[524288,0],[594757],[303440],[174269,14,2],[265296,2],[443939],[261256,10],[291215],[247507,26,2],[330793,2,10],[488706,10,8],[524288,20,0],[524288,0],[636824],[590546],[465418],[371072],[342682,10,109]],
    [[379235,109],[354357],[327619],[230647,34,2],[227801,2],[330864],[315328,10],[346017],[178237,2],[247547],[247327],[131072,2],[152395],[156966,25,14,34,2],[151515,2],[221383],[197698,2],[263806,10,21],[284949,21],[308939],[284240],[146370,2],[197724],[203428]],
    [[120612,14,57],[131072,57,2],[139422,2],[187221],[156461],[131072,2],[150288],[119752,25,14],[100240],[131072,2],[155256],[94717,26],[110718],[89103,14],[108060],[129924,26],[131072,2],[156091],[125123,34],[123007],[60717,25],[42283],[33678],[55139,25]],
    [[42283],[39679],[40639],[42283],[1378,153,58],[1867,58,110],[2048,110],[2193],[2048],[1793],[1197,58],[1498,154],[1876],[1424,155],[1653],[172,54,30],[264,30,83],[444,83,156],[440],[504,157],[512],[231],[258,83],[233]],
    [[128,54,30],[154,30],[257],[169],[128,54,30],[155,30],[227],[166],[110,54],[128,30],[166],[128,30],[154]]] : List (List (List ℕ))).map (fun rs=>rs.map (fun xs=>(xs.headD 0,xs.tail.map (fun j=>primes[j]!))))
  apply OMA.MultiPrimePrefix.segment_by (OMA.MultiPrimePrefix.gcd_reject ({48029639367173406458539805302918893039736940373104054814408919247676290595453993272707274072184302611243599404259474958364167387860250473488050420050017005712519130622166245119917526749962275540807476993476069243368799658461967500384471038394256119821861121609533390,1717278549477202823319494121713402385726592183246468635491977144346438020776701409202259600154523838645771796510695608127147263121298824655920166,11657647137322068397442138784709303755531431878367262755129975037573441588780338789934902211959175554358788636932614923663550903655,24403275029086024594241178199179856027621235833441823572959401968101183399872885550860565323515285089440838}:Finset ℕ)) (by decide) pr bal off low high
    (show ∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 from ⟨_,List.mem_singleton_self _,initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)⟩)
    (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro idx lim
    change idx<48 at lim
    interval_cases idx <;> decide +kernel
set_option maxRecDepth 16384 in
theorem core600625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣600625)
    (flat : (2^a+1)*(∏p∈(600625:ℕ).primeFactors,(1+p^(600625:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*600625*(∏q∈S,q)) : a<50 := by
  rw [show (∏p∈(600625:ℕ).primeFactors,(1+p^(600625:ℕ).factorization p))=602212 by decide +kernel] at flat
  exact original (T:=({7,13,19,37,79,157,313}:Finset ℕ)) (F:=({5,7,13,19,31,37,79,157,313}:Finset ℕ)) (X:=32768) (d:=4805) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap35

/-- Each accepted gcd exhibits a proper factor of the candidate. -/
theorem composite36 (q : ℕ) :
    decide (∃v∈({624381868251354770318125394442618875726141589240569704042268574957246633573928050130664168818938576218166844849962742460669625633584394729986823621844316139215436882120523950356558449829105108889831741079160452378296104225296440338631533771239755177875595393254901013993207928945546634470402049666544591845269894652671863059193796760835672625311985291987630312362931579705850819264090166129943394699462016665730452023157865039086337860401755448151742505651205711717955029827638500016285201819602750992983291949865360448407434429261462112517303518674280806025388730931438325254184711691311001875381624913558805708317872073627538019922473215446869087702828286577977571092639355981067888538527082693334723469624965027807873510067242236586862312333817185517699221994168863574841394098832238489880715133429329580132712159666479919971647206750223264981546735627712528309954710036380786810,479041470987754167965016692664261937429399557381774630327436711219043553999589037434169638525144392688963608732221188383932329621188039871367215904304230176094777129408145908702514016754712234543883949531801684289962682684940007053873547025898839474504686722471323186764435889293206727625898556544446896346308696220360092295717921579274501690216422787810460643130148130609883387160208269167924983372081161637253131012280086881573708053545,1755604581168139906877072592698432966728113258014540938702729674970577354771674400736178515040492735355422729050941456421540875057739522927701529901246208908792426827200170790912778191683697950454212023498483699381436293222808827858067442588585366208418737399767706962746433422687464549940468733617551266030251590754795420674177479149233012504555138152493523312733761783046115244307800464308085124065596135804600606430979699001,81249076691159124783789839133931400191302182039391072775013646818210024760265826058294736351159939813772107612730439390551257742923090285646442593941094198538239247332078913223408427969785537435865793769142071004117817694934725809427125820348494246213330804654994256619356668202219365705342552262231758066537348043727202144450197640404812523175139923008021759937468980439847478439472960837648568691335173292400563860229968709931651682197622810080085682133528050098790224296685238,392132236693167737077538826519819532820522277697850078423119497563964183927465833202222650182192640155234844209595066086050880954918605929962642781823874868326096873379371774605992003660213338011659261933575818518409427219608613265317377065109961228076977055129396088381270748079877192483521791496112667321343249625815766938850426098031741218928164925986500113233011739431371891381540782887225415898582660144751493499931828595042424828126539556320681155532023605049492764924553494524383286538115,281}:Finset ℕ),1<q.gcd v ∧ q.gcd v<q)=true → ¬q.Prime := by
  intro hit
  obtain ⟨v,_,lower,upper⟩:=of_decide_eq_true hit
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) lower upper
section
variable {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣163805)
    (bal : C*(∏q∈Q,(q+1))=2^t*163805*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,181,8191,16381}:Finset ℕ))
    (low : (10*(163805:ℚ)/1048576)*(2^50/(2^50+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(163805:ℚ)/1048576)
include pr bal off low high
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_8 : ¬∃z∈([(31,{3,19,31}),(37,{3,19,37}),(47,{3,19,47}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[524287,131071,6152191,127,1994623,4811647,1048573,190753,92671,271861,487,1447,370687,741343,191,98435053,9397,741373,6007,307945471,49217527,61,5791,1951,23724031,67108351,47448061,16777183,151,79,751,65521,15607,73,15583,33554167,94891903,75181,18793,47,37591,131041,2199006445567,1612760219647,2147483647,6073351807,383,1531,157,1574961151,196870111,11552363551,2405791,72073,4513,113,23167,36037,4194271,4811263,315336163327,388694540287,925068197887,1073733343,139192831,991,761,1523,31,37,255311743,4084987903,10219564441,285067968511,891810086911,1554766275967,1518338047,23104727101,443,227,313,367,59]
  let chunks : List (List (ℕ×List ℕ)) := ([[[144,69,39,21,55,3],[234,39,21,33,3,14],[460,21,33,3],[1010,3,10,30],[3801,10,30,11,23],[8689,30,11,22],[100677,16,34,56,57,40,31,8],[333905,31,8,1,9],[524288,41,1,0],[705038,1,0],[2097152,0],[4162302,6],[6219733,58,59,2],[7096716,59,2],[8091284,2],[8388608]],
    [[7851454],[6970674,2],[7697469],[6791942],[1059372,6],[1178428],[881162,0],[1271011,6],[1413823],[585799],[521979,1,9,12],[758533,9,12,0],[823610,0],[1172525,6],[1293014],[914472,0,17]],
    [[1248331,17,6],[1418997,6],[1570836],[1364350],[1019240],[1006278],[516811],[524288,0],[636794],[524288,9,12,0],[524288,12,0],[524288,0],[654757],[570746],[524288,0],[636197]],
    [[566722],[304526],[166230,56,40,31,8,1],[413428,40,8,1,7,9,12],[1489112,1,9,12,0,13],[28096646,4,58,5,2,24],[872124982,25,70,19],[51418998473,71,72],[1327193066673,73,60,61,74,62],[1807108116750,60],[2953628743379,42],[3411903752711],[2044146875550,61,75,43],[2777207613222,43,42],[3242514181000,42],[3696765310630]],
    [[3103874195773],[1913056858566,43],[2170524576112],[2199023255552,42],[2199023255552],[1855022491992,62,43],[1856002809803],[2051678609943],[1262574678037],[1256180853827],[59029592215],[1219175745,19],[1819453410,76,49],[2021300298,49],[2147483648,44],[2379369047]],
    [[2013270455],[1141534309],[46924113,5,2,24,35],[185566506,24,35],[532966401,26],[2131148911,49],[2147483648,44],[2509902495],[344191770],[128771456,24,35,20],[176989039,35,26,20],[315804005,26,20,50,19],[568356024,20,50,19],[6510065290,63,44,45],[10222300715,44,45],[19767233982,45,51]],
    [[25754751412,51],[26256674867,77],[29003339555],[19302523597],[11890013755,51],[11552363551],[8589934592,45],[9492047022],[7148619610],[748407980,19],[938474606],[671659395],[548665782,15,19],[1024567808,19],[1417614049,63],[1592864505]],
    [[644333010],[364533776,19],[404429416],[345314565],[256821103,20,50],[454422085,15,19],[587108959,19],[698006861],[518138314],[288145403],[252722858,15],[321510144,19],[352148500],[149720018,20],[200562785,15],[241581607]],
    [[134217728,15],[150990473],[56184850,35,26],[65296120,26],[73754257],[62336034],[53113914],[41910642,2,24],[96946385,24,20,25],[134217728,26,20,25],[155206127,20,25],[210531596,25,15],[285053941,15],[375724292],[256193544],[192260673]],
    [[153699849,25,15],[189954653,15],[226355347],[176690765],[143728175],[115984846,25,15],[134217728,15],[134217728],[128613490],[110214615],[49145662,26],[53788399],[36187221,24],[41456874],[31173212],[2097152,0,13,4]],
    [[4540077,13,6,4],[8913256,6,4,5],[42498370,5],[226050363,36,64],[296739228,64],[377140110],[269878935],[16114043,5],[24227874,27],[28317143],[10939777],[8006859,4,5],[9844434,5],[12376644],[8388608],[5878003,5]],
    [[6695999],[2897445,4],[3540284],[2216921],[2097152,0,13,17,4],[3769722,13,17,6,4],[6541802,17,6,4,5,2],[15920817,4,5,2],[37566014,5,2,27],[107518549,27,36],[174500538,36],[206081502],[118729191],[76484776,27,20],[123343589,20,36],[134217728,36,15]],
    [[144236417,15],[164298577],[143581775],[134217728],[87863166],[46183526],[21982001,2,27],[31302378,27],[33554432],[24676309],[20298164,27],[22574140],[10444761,4,5,2],[18531284,5,2],[27289808,2],[34859792]],
    [[24741762],[12751411,2],[15413691],[12165973],[8388608,5,2],[8612021,2],[9749301],[8388608],[7377679,2],[8196810],[7177835],[6541608,6,4,5,2],[10444265,4,5,2],[18529722,5,2],[27286421,2],[34854266]],
    [[24738978],[12750671,2],[15412611],[12165299],[8388608,5,2],[8611684,2],[9748869],[8388608],[7377431,2],[8196504],[7177601],[5382173,4,5],[6943501,5,2],[7892629,2],[8388608],[7664346]],
    [[5935441],[4474421],[2672577,17,4],[4179101,4],[5286777,5],[5939361],[3086078],[2672538,4],[3086026],[2179000],[2097152,13,6,4],[2647811,6,4],[3353482,4],[3899874],[2977151],[2435425,4]],
    [[2711298],[2230649],[1863408],[532710,1,7,0],[939790,7,0,13],[1242934,0,13],[1807099,13,6],[2097152,6,4],[2148052,4],[2327056],[2097152],[2060778,4],[2097152],[1444796],[1231756,13,6],[1374489,6]],
    [[1497144],[1329355],[1033360],[578570,0],[780404,13],[855448],[678985],[545007,7,9,12,0],[586930,12,0],[676145,0],[883820,13,17],[966088,17],[1065239,6],[1148585],[966084],[755205,13]],
    [[814469],[545222,0],[696447],[608959,0],[758916,13,17],[810792,17],[870277],[810790],[672824],[420464,12],[474259],[394520],[455790],[219358,31,37,8,1],[263804,37,41,1],[469912,41,1]],
    [[584589,1,0],[1651412,0],[2298428,6,4],[2812094,4,52],[3186460,52],[3581799],[3115573],[2542582,52],[2788138],[849077],[730642,0],[1018741],[352510,1],[524288,0],[687710],[440603]],
    [[309726,8,1,9],[465207,1,9,12],[660868,9,12,0],[690627,0],[954483],[776184,0,17],[1032988,17],[1147159,6],[1244401],[850376],[861507],[448998],[524288,0],[566510],[486674,9,12],[476671,12]],
    [[524288,0],[580682],[524288,0],[575097],[279640],[287382,1,9],[441704,9,12],[425728],[490400],[271861],[316136,9],[291716],[175663,41,1],[202856,1,7],[288000,7],[274542]],
    [[190753],[243418,7],[226986],[195444,1,7],[260372,7],[247286],[190753],[216853,7],[202301],[131072,57,40,8,1],[152795,53,8,1],[193902,8,1,7],[245209,1,7],[361967,7],[358297],[225103]],
    [[273081,7,9],[258394],[271861],[190753],[182962,1],[255173,7],[239323],[207549,7],[190753],[150163,37,8,1],[187642,8,1],[235282,1],[344107],[262791],[179201,1],[249097]],
    [[203511],[145622,1],[187227],[163616],[109356,31,53,8],[105011,53],[128395],[128916,8],[131072,1],[157241],[123987],[108001,31,37,8],[103454,37],[124945],[126119,8],[131072,1]],
    [[153774],[122248],[96218],[110699],[17383,22,16,34],[23181,16,34],[24315,34,38],[28810,38],[32768],[27929],[26461],[17126,34],[19240,38],[21434],[19164],[9930,16]],
    [[9397],[6568,11,23,54,22,18],[8505,23,54,22,18],[13356,22,18,16],[16532,18,16,32],[21452,16,32],[22076,32,38],[25712,38],[29788],[25014],[24226],[16144,32],[18006],[18133],[16392,16,32],[15983,32]],
    [[17807],[17964],[12625],[8408,22,18],[9836,18],[11761],[9776],[9691,18,16],[11196,16],[10359],[9397],[9643,16],[9397],[8192,22,18],[8471,18],[9599,16]],
    [[9397],[8434],[6229,22,18],[6980,18],[7897],[6949],[7254,18],[8065],[7227],[4865,23,54],[6140,22],[6735],[4513],[4537],[1274,30],[1534,11]],
    [[1716],[1167],[797,3,30],[2065,30,65,11],[2678,65,11],[3455,11],[4313],[3166],[2498,11],[2918],[2343],[891],[656],[377,33,3,14],[577,3,14,46,10],[1263,14,46,10,66]],
    [[2230,10,11,23],[3602,11],[4543],[2558,23],[2871],[2464],[1740,10,11,47],[2048,11,47],[2284,47],[2608],[2267],[1934,47],[2048,23],[2048],[1922],[1610,66,11,67]],
    [[1629,11],[1835],[1775,67],[1638],[1523],[1221],[825,10],[993],[679,10],[789],[654],[520,14,46,78,10],[671,10],[758],[586,10],[651]],
    [[512,10],[532],[570],[469],[343,3,14],[512,14,46],[585],[519],[418],[344,14],[404],[267],[207,21,3,28],[311,3,28],[494,28,10],[543,10]],
    [[598],[512],[392],[296,28],[354],[240],[188,55,3,28],[181,3],[274],[265,28,14,79],[310,14],[358],[299],[245],[215,14],[242]],
    [[132,3],[190],[195,28,14],[219,14],[241],[213],[128,39,33,3],[150,33,3],[201,3],[313],[220],[132,3],[189],[150],[128,3],[139]],
    [[87,68,29],[128,21,29,3],[162,29,3],[203,3,48],[289,48],[342,80],[376,81],[411],[233],[222],[153,3],[208,48],[234],[171],[101],[60,68]],
    [[116,21],[128,3],[160],[98,39,82,21,29],[123,21,29],[128,29,3],[142,3],[191,48],[212],[159],[128,3],[152],[93,21],[115],[116,29],[128,3]],
    [[143],[111],[71],[59]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro i hi
    change i<38 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_7 : ¬∃z∈([(5978143,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,131071,5978143}),(6991903,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,131071,6991903}),(7928863,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,131071,7928863}),(11767057,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,131071,11767057}),(12050431,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,131071,12050431}),(249727,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,249727}),(436993,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,436993}),(524287,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,524287}),(1470151,{3,19,23,31,61,127,151,1447,1471,1951,5791,46327,1470151}),(131071,{3,19,23,31,61,127,151,1447,1471,1951,5791,131071}),(249727,{3,19,23,31,61,127,151,1447,1471,1951,5791,249727}),(436993,{3,19,23,31,61,127,151,1447,1471,1951,5791,436993}),(15607,{3,19,23,31,61,127,151,1447,1471,1951,15607}),(23167,{3,19,23,31,61,127,151,1447,1471,1951,23167}),(4831,{3,19,23,31,61,127,151,1447,1471,4831}),(5791,{3,19,23,31,61,127,151,1447,1471,5791}),(15493,{3,19,23,31,61,127,151,1447,1471,15493}),(1951,{3,19,23,31,61,127,151,1447,1951}),(4831,{3,19,23,31,61,127,151,1447,4831}),(5791,{3,19,23,31,61,127,151,1447,5791}),(1471,{3,19,23,31,61,127,151,1471}),(1951,{3,19,23,31,61,127,151,1951}),(4831,{3,19,23,31,61,127,151,4831}),(5791,{3,19,23,31,61,127,151,5791}),(367,{3,19,23,31,61,127,367}),(487,{3,19,23,31,61,127,487}),(607,{3,19,23,31,61,127,607}),(1447,{3,19,23,31,61,127,1447}),(1471,{3,19,23,31,61,127,1471}),(151,{3,19,23,31,61,151}),(367,{3,19,23,31,61,367}),(487,{3,19,23,31,61,487}),(607,{3,19,23,31,61,607}),(127,{3,19,23,31,127}),(151,{3,19,23,31,151}),(367,{3,19,23,31,367}),(37,{3,19,23,37}),(127,{3,19,23,127}),(31,{3,19,31}),(37,{3,19,37}),(47,{3,19,47}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[2147483647,1994623,1048573,524287,2523963391,5791,1951,4194271,384303103,1447,744727,23724031,23167,2965471,33554167,47448061,6073286143,16777183,131071,255311743,6073351807,1471,733,9661,15607,1518338047,635961343,1776967,1470151,189791743,24100861,4261412863,370687,741373,4084987903,3036667903,536866807,741343,12050431,1213,15583,308101,9859231,11861887,713941,367,92671,607,32679903103,28102783,67108351,15493,31231,10095853567,23534113,436993,136294033,46327,4831,16651,487,365514847,23538433,190650367,155383,6991903,11767057,5978143,127860223,2045763583,379510783,134187607,11769343,19423,1747,33292033,16366108543,48577287697,7331511967711,48972951583,65521,1820936191,5047943167,97172578303,1181461,11743,151,127,7928863,376545823,1116520633873,14663023935421,3060809473,3995647,249727,315495391,131041,73]
  let chunks : List (List (ℕ×List ℕ)) := ([[[29624163,65],[33554432],[27950646,88,66,38],[32980801,38],[34809566,30],[40685955],[29040628,38,54],[33554432,54,30],[34974290,30],[40911170],[34852492],[33128635],[33554432,30,75],[33554432,75],[33554432],[33292033]],
    [[26892005,38],[33035582,30],[33554432],[24622065,38,54],[29674826,54,30],[33159096,30],[33554432],[33067793],[26973794],[28608434,30],[31258800],[3054066,55,3,28,27],[6094495,3,67],[140326808,66,38,17,68,56],[2117475912,89,69],[3210661939,69,0]],
    [[3808352302,0],[5555179544],[4530077610],[2147483648,0],[2491763955],[1785438872,68,70],[43612261085,31,76],[211048646258,76,77],[10631209146371,90,78],[35184372088832,78],[49793373014605,91],[86519042357788],[10077042823456],[275685805131],[56061641578,77,79],[51689110129,79]],
    [[48972951583],[51644712294],[2337448361,69,0],[2583429589,0],[3349821690,92],[3114766718],[2999051893],[463143342,68,56,70],[538604089,56,70],[669221412],[610847281],[536870912],[515576118],[154452828,56],[142133185],[136294033]],
    [[5978143],[6924392,2,28,27,67],[10476042,28,27,67,65],[18287649,27,38],[62313323],[20935247],[15511370,66],[14521311],[10264249,65],[9745791],[10055641],[8388608,27],[9550180],[8224351],[6470530],[3077883,27]],
    [[2978152],[2970504],[2097152,3],[3210411,2],[4310093,93],[4735801],[2323188,2,28,27],[2759966,28,27],[2732039,27],[2611261],[2660890],[2244669,27],[2097152],[2196416],[1618001],[672538,94,55,3]],
    [[832723,55,3],[826221,3],[1109648,2],[1200384],[1073467,2],[1146847],[647657,3],[842309],[846143],[524288,55,3],[524288,3],[592709],[621273],[457327],[103822,12,46],[133950,18]],
    [[170823],[114513],[87918],[28816,5,23,51,12],[38408,23,51,52],[57434,51,52,57],[69256,57],[81429],[67829,57],[77255],[64052],[40340],[42793],[32768,51,12,52],[32768,12],[36511]],
    [[35457,52],[39162],[34327],[28418,12],[32391],[32148,52],[32768],[26623,51],[25894],[17894],[15180,58,5],[20563,5,23,24,59],[29203,23,24],[32768,24],[38460],[32768]],
    [[24996,24,59,12],[28846,59,12],[28094],[32185],[23808],[27465],[23099,59],[21765],[19101],[19421,24],[21668],[10949,5,23],[12997,23],[14637],[12091],[10617]],
    [[9131,6,58,5],[14966,58,5],[20173,5,23,24],[28424,23,24,12],[32768,24,12],[37120,12],[42839],[34865],[32768,12],[32768],[31661],[24423,24,12],[28085,12],[31241],[26775],[22608]],
    [[19073,24],[21236],[10838,5,23],[12840,23],[14439],[11955],[10512],[8192,58,5],[9416,5],[10892,23],[12021],[9170],[7936,5],[8192],[7760],[2144,60,47,22,9,6]],
    [[3383,47,22,9],[6312,22,39,9,5],[14766,39,9,5],[161067,40,12,80,46,18],[820530,80,46,18,41,32,3,10],[14211591,1],[37125246],[2445590,41,32,3,10,1],[6020078,3,1,13],[134217728,42,43,17,11,71],[1401723791,71,95,61,8],[4637417423,0],[7097604247],[2147483648,61,8,25,0],[2700410825,25,0],[3284584209,0]],
    [[4653211472],[3706587799],[3127529322,25,0],[3775627516,0],[5161065165],[4152783029],[2147483648,0],[2634187848],[2343745057],[1716732082,25],[1935581565],[2013836740,25],[2147483648,0],[2380047015],[536870912,61,8],[533099123]],
    [[536870912],[259779848,11,71],[1457626914,61,8],[1819275924],[2131269674],[258126423],[188541788,15],[281884077],[134187607],[8388608,13],[9167862],[7553477],[5432073,3,33,10,1,13],[24562601,1,13,43,17,62],[103184184,43,17,62],[205459650,17,29,63]],
    [[1100102105,29,63,19,8,26],[1877390734,63,19,8,26,81],[3681328700,26,0],[7112080440,0,34,16],[9436867142,34,16],[11301766300,16],[13034302599],[10615005466],[8319056685,16],[8589934592],[7881180695],[5010681100,34],[5491848871],[3051361399,8,26,81,0],[7049333894,26,0,31,82,16],[20724925201,0,31,16]],
    [[58110514467,31,16,48],[280483352330,48,83],[549755813888,83],[790268049113],[342220992842],[137438953472,48],[165883922287],[65376144550],[31756750690,16],[40974099381,48],[45004585061],[27404789974],[8977283042,31,82,16],[10338505429,16],[11569412732],[8837402205,16]],
    [[9862485666],[9891068868],[7993882210,16],[8589934592],[6711774416,16],[7392589127],[7686615622],[4642381802,0,31],[6274430874,31,16],[6910348228,16],[7439394681],[6707536322],[5034107138],[2971070744,0],[3917961653],[3881182738]],
    [[2371762400,26,0],[3232986885,0],[4140037157,34],[4420010569,31],[4726404832],[2942733182],[2147483648,0],[2474171066],[1820936191],[1604087681,19,26],[2601995258,26,0],[3948117997,0,35],[5439509346,35],[6237599343,16],[6731423844],[4427857170]],
    [[3376598685,35],[3667921242],[2030984287],[1589227546,8,26],[2147483648,26,0],[2463698402,0],[3066983429,35],[3273627733],[2356658090],[1934533034],[1382855534,26],[1637128942],[1255192368],[222678300,63],[208240192],[190795102]],
    [[150799093,62],[238307804,29],[266157353,19],[291479111],[128760894],[46695781,17],[58282775],[28826241,17],[32858925],[27431216,62],[25647397],[23538433],[10633821,1,13],[19134876,13,43],[33616471],[22106632]],
    [[15165678],[8814070,1,13],[15792752,13,43],[33554432],[18218312],[12541778],[7026774,13],[8388608],[6410643],[4667536,10,2,1,13],[7243454,2,1,13],[12355687,1,13,43],[25539253,13,43,11],[60088424,11,49],[76164200,15],[87925833]],
    [[60930274],[31123452,11,49],[33554432],[28573251],[28056157],[18927499],[13530136],[8429681,13],[11046398],[8388608],[6843407,1,13],[8388608,13],[9488802],[8194082],[5604274,13],[6478845]],
    [[5258756],[2805822,1],[3265124,13],[3669111],[2723903],[2001348,41,32,3,10,1],[2488342,32,3,1],[5647595,3,33,1,7],[28826216,1,7,42,17,11],[205458413,17,11,50,29],[1100066627,29,19,8],[1877287411,19,8,25],[3051088461,8,25,0,4],[7047877358,25,0,4],[8806508643,0,4],[14233963567,4,53]],
    [[21981954956],[15609429558],[11729900264],[8975216173,4],[11539976658],[8589934592],[3562421139,0,4],[4618603957,4],[5215042253],[3961842593],[3880796364,4],[4293385414],[3339436427],[2371597497,25,0],[2669422990,0,4],[3348038333,4]],
    [[3650704646],[2887564331],[2942511060,4],[3173765399],[2059140295],[1589153506,8,25],[2147483648,25,0],[2147483648,0],[2609658403,4],[2789950693],[2356515631],[1717558169],[1382799474],[536870912,15,50,29,19,8],[1537746127,29,19,8],[2867067343,19,8,0,4]],
    [[11398863403,0,4,20,53],[20982744114,4,20,53],[37053102031,20,48],[59889434997,48],[67636367020],[39879081319],[26761329724,53],[32075245292],[24115242803],[16827117883,20],[20978916941],[13163599341,53],[14515468411],[12398794145],[6137858881,0,4,34,20],[8589934592,4,34,20]],
    [[9518163122,34,20],[11140526358,20],[12583126053],[10551703111],[8731717443,20],[9593784852],[8589934592],[7428145574,34,20],[8536977531,20],[8589934592],[8139205037],[6875799265,20],[7480737644],[6615406827],[3622058860,4],[3978936626]],
    [[3120238735],[2245320059,8,0],[3853481261,0,4,35],[5051434283,4,35],[5773640859,35],[6552257010,20],[7026009183],[5637556724],[4325157613,35],[4815020758],[4237582865],[2773189512,4],[2977670611],[2147483648,0],[2258547985],[916312208,29,19,8,36]],
    [[1398643017,19,8,36],[2147483648,8,36,0],[3084687652,36,0,4],[5231908752,0,4],[7239077541,4],[8589934592],[6141198290],[3928418568,4],[4351747995],[3379728332],[2652519702,0,4],[3324786488,4],[3623076141],[2867795769],[2397004290],[1889953563,36]],
    [[2147483648,0],[2611389373,4],[2791929190],[1718414942],[1232193161,8,36],[1598220543,36],[2029843675],[1473809006],[1104403829,36],[1294634475],[1043531991],[562001239,19,8],[666850945,8],[761197040],[627553234],[536870912,8]],
    [[591690538],[536870912],[262964945,29,19],[291848450,19],[317796691],[283847524],[222676846],[44542888,42,17,11,14],[65765973,17,11,14],[91341313,11,14],[125990001,14,15],[142738905,15],[181805191],[134217728],[113389040],[82003371,14,15]],
    [[99345644,15],[116816137],[93552238],[76472025],[54966830,11,14],[65867564,14,15],[76609418,15],[86596432],[73117727],[62250856],[51441752,14,15],[57767712,15],[63269905],[55759832],[49208920],[33554432,17,11]],
    [[35742396,11],[40052600],[34217689],[32858893,11],[33554432],[31565823],[11492363,1,7,42],[22106616,7,42],[33554432,42,11,14],[44439348,11,14],[52659384,14,15],[60582484,15],[67796082],[58025975],[49952461],[36440117,14]],
    [[40066131],[35123029],[27186463,11],[30056747],[14892934,42],[17037626],[12728802],[7391663,7],[8388608],[6361398],[4802517,2,1,7],[7137535,1,7],[8388608,7],[9396514],[8125169],[5800007,7]],
    [[6435687],[5230287],[2777045],[2606843,3,33,10,1],[4620096,33,10,2,1,7],[7567574,10,2,1,7],[13465011,2,1,7],[91437230,11,49,50],[126172562,15,50],[134217728,50],[152595204],[134217728],[102104340,50],[116929933],[101295699],[26003740,7,17,11]],
    [[38145173,17,11,49,14],[45541169,11,49,14],[52777849,14,15],[59458020,15],[65303208],[57333080],[44145158,14],[49581054],[50430170],[43094484,14],[47447172],[36206167,14],[39783486],[41516373],[29241028,11,49],[32063908]],
    [[28102783],[28212567],[17471360,17],[18875387],[11197987,1,7],[17251036,7,72],[23220035,72],[23175216],[16616934],[13440772,72],[12664625],[8505404,7],[9739845],[8388608],[6602657,2,1,7],[9756757,1,7]],
    [[14996434,7],[20139977],[11700964],[8388608,7],[8490965],[7439139],[6375887,1,7],[7967702,7],[8388608],[7045247],[5402150,7],[5875088],[4961685],[3481172,10,1],[4479516,1,7],[5510873,7]],
    [[6188460],[4917145],[3976949],[2979362,1],[3402942],[2875255],[2597057,10,2,1],[2905741,2,1],[3622840,1],[4162920],[3243218],[3072701,1],[3400062],[2827118],[2097152,1],[2097152]],
    [[2097152],[878810,32,3],[1151897,3,33],[1771483,33,2],[2097152,2,1],[2164367,1],[2379537],[2097152],[2061746,1],[2097152],[1363794],[1266936,2],[1408782],[1006119,3,33,10],[1397252,33,10,2],[1614611,10,2]],
    [[1637544,2],[1882538],[1814143],[1382983,2],[1553756],[1544233],[1134412,10],[1082791],[944801],[1100858,10,2],[1054984,2],[1151531],[1190104],[752903],[382902,46,18,41,32],[524288,18,41,3]],
    [[813434,41,3,44,37,10],[859272,3,44,37],[1161058,44,37,2],[1125990,37,2],[1289160,2],[1436315],[1236652],[1307304,2],[1435104],[1260774],[795884,37],[891604],[951142],[1045502,44,37,10],[1006979,37],[1115176,2]],
    [[1206855],[1146563,10,2],[1110056,2],[1200861,84],[1181461],[1230668,84],[1181461],[1002802],[758998,37],[829794],[882607,10],[826485],[756228],[524288,3],[609528],[610472]],
    [[524288,41,32,3],[524288,32,3],[544010,3],[694752],[612725],[553270,3],[683856],[613157],[355948],[418966],[168801,96,18],[193760,18],[272847],[232505],[188346,18],[249629]],
    [[209349],[62975,5,40,73,12],[342338,57,18],[675706,18,3],[1382062,3,44,10],[1945894,44,10,2,28],[2052254,2,28],[2097152,28],[2097152],[1953899],[2034982,2],[2097152],[2097152,28],[2097152],[1856212],[1374710]],
    [[1365651],[883177,44,10],[830382],[827068],[510508],[94950,73,12,46],[131072,12,46,18],[245391,18,64],[339212,64],[401878],[282580],[147648,18],[190101,64],[208304],[165806,64],[179487]],
    [[131072,18],[150934],[103814],[86288,12],[125123],[81417],[18749,40],[20838,73],[22883],[8876,9,5],[18151,5,85,40],[24566,85,40],[29753,40],[32768],[28282],[20834,40]],
    [[23446,12],[25605],[20102],[10176],[8192,5],[9143],[6942],[5495,9],[8037,5],[8192],[4201],[3036,22,39,9,6],[4635,39,9,6],[6798,9,6,5],[8895,6,5],[14343,5]],
    [[18072,24],[20002],[10201],[8192,5],[8858],[7536],[6321,6,5],[8192,5],[8192],[6954],[5778],[3836,9,6],[4923,6],[6233,5],[6847],[4587]],
    [[3679,6],[4365],[3489],[2834,9,6],[3386,6],[3958],[3224],[2446,6],[2731],[2360],[2048,47,9,21,74],[2597,39,9,21],[3160,9,21],[3862,21],[4943],[3848]],
    [[3053,21],[3691],[3044],[2152,21,74],[2450],[2048],[2148],[2048],[2048,39,9,21,6],[2052,9,21,6],[2327,21,6],[2680,6],[3026],[2583],[2322,6],[2577]],
    [[2249],[2048,21,6],[2263,6],[2505],[2194],[2048,6],[2190],[2048],[1838,21,74],[2048,6],[2048],[1747],[1835],[1182,45,60],[1742,60,22,9],[2088,22,9]],
    [[2919,9],[3656],[2440],[2048,9,6],[2089,6],[2340],[2048],[1980,6],[2048],[1560,9,21],[1749,21],[1984],[1745],[811,60,47,22],[972,47,22],[1157,22]],
    [[1374,39],[1549,9],[1735],[1121],[935,22],[1072],[911],[769,47],[880],[746],[512,86,45],[711,45],[848,22],[938],[579],[493,45]],
    [[512],[414],[251,97,87],[436,87,45],[669,45],[818,22],[920],[511],[415,45],[467],[197,86],[227]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_8 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<56 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_6 : ¬∃z∈([(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[4194271,33554167,2147483647,524287,1048573,1176583,55935223,2991103,2965471,67108351,189791743,741373,23928577,33292033,370687,23534113,24100861,11767057,5791,131071,12050431,889087,47857153,536866807,147073,379510783,16777183,11861887,23928823,1447,6991903,94089727,376545823,1266669841,1471,23538433,255721471,511442941,111946567,68113183,6121618423,7927,12058531,1518321151,1073733343,6942073,367,2293,216967,438587263,150602623,2147477503,5978143,11479681,37,127,151,991,3967,23167,46327,7933,487,1951,4831,94207,28450783,2820703,2114803,7928863,765202303,4261412863,31,107077,384303103,867871,607,131041,11469823,633335071,2042610463,1531428991,3062857981,8525731,249727,436993,5739841,536281351,136294033,2915838973,23,47,61,733,3426463,65521,92671,24111727,2888368753,2533340287,11769343,15493,15607,1470151,1776967,3995647,8522758417,24486477823,229110677503,642818173,28429208503]
  let chunks : List (List (ℕ×List ℕ)) := ([[[96,90,72,54,91],[137,72,54,55],[372,54,92,55,56,46],[2048,46,57,29,34],[3296,93,57,29,47],[5986,57,29,47,58,18],[10673,29,18,41],[32768,18,41,59],[70354,41,60],[301551,60,73,19,48],[630199,73,19,48,3],[1225305,19,3],[33554432,94,0],[306343575,9],[536870912,25,74,49,23],[536870912,74,49,23]],
    [[598957342,49,23],[693691412,23],[796624070],[674171526],[587621936,23],[659844526],[573554553],[536870912,49,23],[586489519,23],[658416979],[572475657],[536870912,23],[562111764],[536870912],[134217728,1],[177726591]],
    [[2097152,4],[2109329],[1456560,48,3,75],[2126532,3],[4293161,4,0],[6516544,0],[7485746],[4693508],[2097152,75,4],[2097152,4],[2264917],[2170391],[1411164],[710541,3],[1069327,4],[1190759]],
    [[859558],[335812,19],[524288,3],[645937],[469990,48],[477932],[280182],[82951],[53005,59],[68730],[36814],[13084,41],[15670],[12333],[8192,47,58,18],[9772,18]],
    [[12384],[9974,18,61],[12049,61],[14206],[11408],[9242],[6479,18],[7532],[7049,18],[8025,61],[8192],[6675],[4937,29],[7493,18],[8192,41],[8192]],
    [[4268,47,58],[4195],[4782],[3080],[2107,29,34],[2466,34],[2962],[2459],[2048,34],[2281],[2048],[664,55,56,46,62,76],[1663,56,46,62,76,29,34],[6981,62,29,34,63,64,18],[422685,95,96,65,19,24,14],[574074,65,77,19,24,3]],
    [[1469614,77,19,24,3],[19438453],[23247214,0],[34800192,12,1],[33554432,1],[36598922],[38092441],[7420654,5],[16116859],[2097152,4],[2392170],[1021638,19,24,3,21],[3713256,3,21,7],[8791009,21,4,7,0],[25652669,0,26],[40482772,26,66,1]],
    [[50671904,66,1],[59503381,1],[69821572],[57966794],[45928800,1],[51842255],[45007905],[29398592,66],[32168615],[21914046,7,0,78,42],[33554432,0,28],[90110578,28,1],[131321042,1],[153177749],[116091032],[36385740]],
    [[33554432,78,1],[33554432,1],[34236157],[33554432],[21751962],[21585419],[9537348,0],[11767117],[10338850],[4746272,0],[5351897],[3451441],[2097152,3,5],[4641626,4,5,7],[8328192,5,7],[16153955,7]],
    [[28097910,28],[32931557],[8388608],[7665778,7],[8245941],[4395381],[2490777],[1522678,21,4],[1480143,4],[1723417],[1732308],[923419],[1225747,24,3,21],[2460924,3,5],[5565439,4,5,7,0],[8388608,5,7,0]],
    [[19330205,7,0,42],[33554432,0,28],[86880870,28,1],[134217728,1],[165917875,50],[186460051],[117236621],[33554432],[31383242,97],[29334453],[18592155],[8799845,0],[11136313],[9737983],[8388608,7,0],[8388608,0]],
    [[9982815],[8981725],[5488959,0],[6315448],[6257354],[3111779,7],[2991103],[1776064,21,4],[1775713,4],[2067478],[2020516],[1154042],[753292,3],[1147750,4],[1288822,5],[1447365]],
    [[773594],[548178,65,19,24,14,3],[1064220,19,24,14,3],[2966522,14,3,67,8],[6925066,3,11,8,0],[35589775,8,0,27,26,35,12,13],[134217728,26,12,13,9],[230176480,12,13,9,10],[505035079,22,9,10],[1270846351,10,79],[2147483648,79,43,80,2],[2300550706,43,2],[2633010834,2],[3421427860],[2947069943,98],[2888368753]],
    [[2281444461,80,2],[2147483648,2],[2702059885],[2821470440,99],[2653492121],[2147483648,2],[2397319999],[2527876110],[1271545064],[823019946,10,23],[1192342750,23],[1417157403],[924222718],[536870912],[354657855,10],[409288130]],
    [[292983382,10],[324269509],[249054574],[160319527,22,9],[210747873,9,10],[271692649,10],[302638046],[228903456],[193305201,10],[208471698],[141300780],[140086230],[75776624,27,26,35,12,1],[126139895,26,12,1],[190470879,12,1,10],[331664677,1,22,10]],
    [[843388588,10],[1235573596,44],[1346226351],[548874480,10],[691774477],[378968591],[295204121,10],[326992056],[203217416],[137502854,1,22],[194407962,22,10],[273876163,10],[305349767],[209754865],[173009203],[140591924]],
    [[105581186,35,12,1],[128371541,1],[145803429],[127561344,1,22,38],[144759151,22,38],[184655525,38],[179415065],[136706127],[134217728,38],[134217728],[119026029],[131428071,38],[124106037],[83005659,1],[100820504],[82666160,1,22]],
    [[100320079,22],[117986342,38],[111946567],[94301267],[88229932],[43803967,26,12,13],[52345922,12,13],[53056846,22],[57619711],[50794251],[43280316],[41762808],[41029578,35,12,13],[40290220],[40210064],[38896954]],
    [[34390968],[34332550],[33554432],[14877556,8,0,27],[23186475,0],[33554432,12,1],[33554432,1],[33554432],[34771161],[19926150,27],[22643070],[16341564],[8311432,0],[8388608],[7850962],[5689939,4,67,8,0]],
    [[8388608,67,8,0,45],[8388608,8,0],[9757529,0],[11702074],[9128945],[8941989,0,45],[10316653,45],[8529746],[8388608],[8474105,45],[8130990],[7000124],[5696940,8,0],[6603010,0],[7439588],[6309037]],
    [[6465256,0],[7154527,45],[6942073],[6217067],[2820703],[3194803],[2097152,14,3,5],[3506627,3,11,5,8],[9895975,4,5,8],[36810612,8,27,35,12],[1232892324,10],[2177062336,43,81,51,2],[2472497231,81,51,2],[2380721224,51,2],[2677558847,2],[3670753150,82]],
    [[4078038091],[3213069470,82],[3520864281],[2734899320,2],[3569544736],[3190714904],[2147483648,51,2],[2276158391,2],[3055218428],[2731389240],[2377955278,2],[3056307459],[2774280425],[49650515,12],[50025437,22],[55865052]],
    [[35272219],[35186251],[33085570,8,27,26,35,12],[129678401,26,12],[241469782,12,50,10],[826748506,50,10],[1832983602,10,43],[8101160995,43,2],[11937401345,2],[32254425425],[11642977870],[2084651881],[1464848690],[278708945,10],[317571757],[270107682]],
    [[148127553,22],[214528434,50,10],[250163375,10],[288143385],[241867598],[34737551,26,12],[41981126,12],[40974924],[33554432],[33554432,35,12],[33554432],[33554432],[31229294],[31161885],[13708023],[6653821,5,8]],
    [[10855423,8],[17123756],[8388608],[4995441,8],[6007410],[3976888],[3294818,4,5,8],[4463611,5,8],[6527102,8],[7993212],[5103794],[4297741,8],[4888083],[3631007],[2127879],[1398899,3,11]],
    [[2097152,11,4],[2189256,4],[2572967],[2097152],[1659905],[1494367,4],[1663727],[981677,24,14,3,21],[1608150,14,3,5],[2097152,3,11,5],[3562490,11,4,5,8,7],[5424280,4,5,8,7,0],[8388608,5,8,7,0],[13389263,8,7,0,83,27,42],[19762860,7,0,42],[32079153,0,28]],
    [[59198007,28,1],[74571715,1],[91521757],[69401483],[33554432],[29788561],[19185553],[16870775,0,27],[25377018,27,28],[30882850,28],[33554432,1],[33554432],[27837177],[19139196],[17344043,83,27],[17393786]],
    [[19366710],[12926550],[14563455,42],[13661490],[12465135],[8984047,7,0],[9803977,0],[12175662],[10606885],[8388608,0],[9071754],[8448434],[8087486,8,7,0],[8423201,7,0],[9037838,0],[11015937]],
    [[9833839],[8388608,0],[8411931],[8388608],[6239489,7,0],[6284537,0],[7181207],[6981315],[5341255,0],[5975373],[5976349],[4704050,5,8,7,0],[6584391,8,7,0],[7825486,7,0],[8249115,0],[8388608]],
    [[8388608],[6696743,0],[7724515],[7415960],[5305151,7,0],[5206933,0],[5807765],[5832060],[4542299,0],[4992898],[5113710],[4545577,8,7,0],[5104454,7,0],[4982607,0],[5530062],[5590424]],
    [[4370642,0],[4786269],[4926981],[3896877,7],[3682907],[3337495],[2673596,5],[3298135,8,7],[3635036,7],[3370544],[3026548],[2406128],[2112403,4,5],[2467461,5,68],[2902198,68],[2298284]],
    [[2114803],[2423149,68],[2114803],[1814862],[1210694,3,11,21],[1656955,11,21,4],[1925988,21,4],[1949135,4],[2097152],[2097152],[1640973,4],[1847491],[1838532],[1370564,21],[1320129],[1149550]],
    [[1295131,21,4],[1246748,4],[1362460],[1403474],[913481],[662629,14,3],[806860,3,11],[1144343,11,4],[1313266,4,5],[1466303,5],[1636231],[1447945],[1258826,5],[1382046],[905398],[910190]],
    [[625227,3],[809919,11],[878468],[700582],[543807,19,24,14,3],[969714,24,14,3],[1571107,14,3,5],[2097152,3,11,5],[3409833,11,4,5],[5078120,4,5,0],[7763763,5,0],[11460831,0],[14240211,100],[13360574],[8388608],[7341345,0]],
    [[8388608],[5558853],[4441488,5,0],[6081196,0],[6783740],[4804926],[4299946,0],[4639703],[2572747,5],[3146008],[2324138],[2097152,4,5],[2393250,5],[2800074],[2351540],[1767823]],
    [[1192549,3,11],[1627305,11,4],[1886045,4],[2097152],[1802100],[1347357],[1276946,4],[1382144],[654993,14,3],[795567,3,11],[1125460,11,4],[1288458,4,5],[1435444,5],[1597898],[1417846],[1236013,5]],
    [[1354598],[891201],[898204],[619548,3],[801758,11],[868876],[694468],[558836,24,14,3],[657434,14,3],[771451,3,11],[1025810,11],[1138313,4],[1233999,5],[1333929],[844699],[856508]],
    [[626275,3],[782508,11],[837775],[691301],[463164,14],[524288,3],[563985],[467066],[9210,34,63,64,18],[19249,63,64,18,101],[66795,18,102,59],[496801,60,19,84,85],[1749101,19,84,85,3,103],[24460525,104,105,0,86,52,30,69,17,20],[134217728,17,13,9,31],[792315108,36,32]],
    [[1148008557,32,37],[1651522973,37],[2147483648,2],[2563094040],[1480278806],[1003459746],[157788222],[152842825,31],[147310390],[134217728],[35977356,0,52,30,17,20,13],[92891643,52,30,17,20,1,39],[2205995752,25,87,70,33,2],[4278457536,70,33,2],[8011188057,33,2,40],[10305369346,2,40]],
    [[23776187594,40],[34359738368],[12391382653],[10817674347,40],[12380365192],[8589934592],[4962096007,2],[7743853336],[5985239125],[2797181272,70,33,2],[4408814245,33,2],[5410114189,2],[8589934592,40],[8995802600],[6657337978,40],[7320792573]],
    [[2871958258,2],[4310540811],[3859307375],[2903546783,33,2],[2990963071,2],[4169933960],[3817610785],[2150422644,2],[2867666260],[2814602682],[490707768,1,6,88,25],[55039911681,71,106,107],[2476032951665,108],[16269977275520],[99314036853],[56438269175]],
    [[1114454229,88,25],[2233009173,2],[2990579185],[1475537228],[536870912],[536870912],[145465074,20,15,1,39],[2527306230,32,33,2],[5734988410,33,2],[7674906206,2],[10916824926],[8589934592],[2526102987,2],[3435436901],[3269135904],[299981101,1,39]],
    [[833859455,39,109],[9812183955,44,2],[65233787628,110],[67727905198],[21681007353],[642818173],[394927950],[227740839,39],[263088479],[147465256],[165695255,16,1,31],[325580114,1,31],[805126886,31,25,87],[1775040078,25,44],[2319657550,44,2],[2828956039,2]],
    [[3707444321],[2973967519],[2058643618],[948921438],[773003090],[370690532],[255988745,31],[272345050],[162460059],[115787954,39,31],[112963256],[108811437],[88214674],[54088737,30],[126847081,6,9],[134217728,9]],
    [[159185503],[134217728],[48758469,17,20,13],[62062429,20,15,6],[127969697,15,16,6,9],[190782179,16,6,9],[661618241,9],[7930722036,2],[11350819112],[289536374,9],[509250539],[266563436],[187213281,6,9],[281395339,9],[484592001,32],[536870912,23]],
    [[536870912],[259647604],[134217728,9],[160957481],[134217728],[84291041,6,9],[99246966,9],[116472098],[96399205],[69807903,9],[77912577],[73562537,16,13,6,9],[98656447,13,6,9],[109173877,6],[134217728],[115655519,9]],
    [[134217728],[112430141],[75137523,6],[86796911],[82616924,9],[92061665],[80957874],[46280468],[39454133,20,15],[54257871,15,16],[67161213,16,9],[87474863,9],[98134631],[73272024],[66787710],[45861192]],
    [[45729355,16,13],[52898700,13],[51146628],[43460646],[33554432],[34913976,86,52,30,69,17,20,1],[52918284,30,53,17,1],[119414170,53,17,1,6],[568618521,6,25],[9819971159,2,89,71],[21712711637,89,71],[36337104434],[34359738368],[11845210408],[12760489866],[668828684]],
    [[515365983,6,32],[2774101883,32,2],[16325483748,2],[111291957885],[4135384327],[536870912],[141435905,6],[189302220],[134217728],[85926467,17,1],[139987230,15,1],[345499783,1],[2283255970,44,2],[2899911997,2],[4023174533],[3065878721]],
    [[240196788],[109238146,31],[100782492],[70530959,15,1],[100714872,1],[134217728],[89302336],[60925406],[51345784,30,1],[110269409,1,6],[134217728,6],[167306868],[134217728],[58850360],[46518301,69,17,20,1],[75848644,20,1,6]],
    [[152390844,16,1,6],[414448541,6,25],[957709751,25],[1280966459],[465257445],[279187807,6],[536870912,25],[536870912],[209455149],[98001786,6],[118819692],[87747246],[57810158,20,15,1,6],[111116790,15,16,1,6],[155599162,16,1,6],[439070114,6,36]],
    [[1100287361,36],[1931236323,37],[2341637530,2],[3153865687],[530084941,37],[536870912],[290148239,6,36],[536870912,36],[592846750,37],[670577777],[327282571],[215564276],[153216987,1,6],[281973245,6,36],[536870912,36,32],[559691613,32,37]],
    [[657407616,37],[754374781],[628467185],[536870912],[316918508],[211019024],[134217728,6],[169265376],[134217728],[76635123,1,6],[99318758,6],[120761145],[88801548],[69843414,6],[79808714],[64473636]],
    [[68579888,16,1,6],[89896987,1,6],[115736763,6],[134217728],[103798777],[82658373,6],[94266971],[76384181],[52594570],[43657942,20,1],[62539249,16,1],[79794020,1],[99515152],[74038908],[48967295],[37974378,20,15,1]],
    [[51498175,15,16,1],[62983378,16,1],[80518449,1],[100644451],[74662199],[62654785,1],[74200894],[59050640],[43873915,1],[49239156],[41928723],[44025022,16,1],[50631321,1],[56747678],[48577643],[37717244]],
    [[30140915,30,53,17],[33554432,53,17,13],[42543751,17,13],[53308763,15],[74364904,6,9],[89186369,9],[106953972],[86321911],[39021548],[33729719,15],[41091375],[33554432],[33554432,17,13],[34119014,15],[39904199],[33554432]],
    [[31933894,15],[33554432]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_7 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<57 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_5 : ¬∃z∈([(524287,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,131071,524287}),(741343,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,131071,741343}),(2562943,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,131071,2562943}),(3524047,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,131071,3524047}),(160183,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,160183}),(254803,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,254803}),(499423,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,499423}),(524287,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,524287}),(741343,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,23167,741343}),(46327,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,46327}),(92671,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,92671}),(127423,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,127423}),(131071,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,131071}),(160183,{3,11,31,61,79,157,313,1951,2503,5791,15607,20023,160183}),(23167,{3,11,31,61,79,157,313,1951,2503,5791,15607,23167}),(46327,{3,11,31,61,79,157,313,1951,2503,5791,15607,46327}),(92671,{3,11,31,61,79,157,313,1951,2503,5791,15607,92671}),(20023,{3,11,31,61,79,157,313,1951,2503,5791,20023}),(23167,{3,11,31,61,79,157,313,1951,2503,5791,23167}),(46327,{3,11,31,61,79,157,313,1951,2503,5791,46327}),(7963,{3,11,31,61,79,157,313,1951,2503,7963}),(15607,{3,11,31,61,79,157,313,1951,2503,15607}),(20023,{3,11,31,61,79,157,313,1951,2503,20023}),(23167,{3,11,31,61,79,157,313,1951,2503,23167}),(5791,{3,11,31,61,79,157,313,1951,5791}),(7963,{3,11,31,61,79,157,313,1951,7963}),(2503,{3,11,31,61,79,157,313,2503}),(2683,{3,11,31,61,79,157,313,2683}),(5791,{3,11,31,61,79,157,313,5791}),(7963,{3,11,31,61,79,157,313,7963}),(487,{3,11,31,61,79,157,487}),(1447,{3,11,31,61,79,157,1447}),(1951,{3,11,31,61,79,157,1951}),(487,{3,11,31,61,79,487}),(631,{3,11,31,61,79,631}),(109,{3,11,31,61,109}),(127,{3,11,31,61,127}),(439,{3,11,31,61,439}),(487,{3,11,31,61,487}),(79,{3,11,31,79}),(109,{3,11,31,109}),(127,{3,11,31,127}),(43,{3,11,43}),(79,{3,11,79}),(109,{3,11,109}),(127,{3,11,127}),(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[2147483647,189759487,47439871,94891903,524287,1281463,379518967,175797247,1048573,160183,1518270463,131071,1073733343,4194271,499423,2147477503,23167,741343,41007103,738197503,2562943,2892164383,225539071,92274421,63926143,164027263,92671,33554167,254803,127,16777183,85843,1447,32619091,536866807,2965471,741373,20023,7963,5791,487,157,3524047,14096191,67108351,1249995841,738196051,46137211,46327,63703,313,4999983367,451078141,112769491,127423,370687,15607,1951,624997921,56384413,12144607231,249727,2683,6907,631,439,991,32614783,28192207,92561121607,12146163703,335927834623,440527,5023,877,79]
  let chunks : List (List (ℕ×List ℕ)) := ([[[8506883,17,8,20,42,13],[38474321,42,13,43,30,33],[134217728,30,2,44,3],[321944537,2,44,3,1],[588664169,44,3,6],[2147483648,6,34,10,0],[3079539939,34,10,0],[5899627986,10,0],[8589934592,0],[11948904095],[8589934592],[3705943547,0],[5049811918],[4080413693],[2570175991,10,0],[2992297229,0]],
    [[3949630351],[3330732437],[2147483648,0],[2589094965],[2307969108],[1218666241,6],[1663912855],[676047843],[536379349,3,1],[748835996,1,34],[1115755759,34],[1349469607],[847325305],[563556259,34],[617579733],[448846564,1]],
    [[536870912],[374956971],[158313547,44,3],[197051871,3],[238287361],[183878065],[146382547,3],[167976230],[138985481],[111590554,43,30,33,27,18,2,3],[168347081,30,27,2,3],[756262866,3,1],[2147483648,1,0],[8765295584,0],[15497455273],[2368358042]],
    [[1132324378],[289304765,2,3,1],[536870912,3,6],[853966129,6],[1051048998],[546560784],[387841893,1],[467460570],[331410039],[239034339,3],[302543748],[197553627,1],[216320785],[169455225,33,27,18,2,3],[230943321,27,18,2,1],[536870912,18,2,1]],
    [[3985499729,12,0,21],[5770382515,0,21],[8589934592,21],[8589934592],[5767601330],[5500434473,21],[5455806067],[3752129862],[2147483648,6,58,12,0],[3258475189,58,12,0],[4801462414,12,45,0],[8589934592,45,0,51],[16305215871,0],[56305510476],[12663009134,51],[16050475753]],
    [[8589934592],[7796078673,0],[11121724902],[7420978126,51],[8468375423],[4361456921,0],[6125003708],[4351822693],[2147483648,12,45,0],[2641112469,45,0],[3348647114,0],[4760734719],[3613780791],[2552576336,0],[3476296743],[2822233223]],
    [[2227879134,0],[2845165685],[2392361974],[569277057],[435180222,2,1],[1122920589,6],[1490404653],[536870912],[388582333,6],[424830314],[257008996],[265075521,18,2,3,7,1,22],[492452838,2,3,7,1],[1213092229,3,7,6,46,19,12],[6828649240,46,19,12,0],[12533073809,12,0]],
    [[130975308062],[28466546940],[14621878752,12,0],[137438953472],[32533020243],[10139120412,0],[17483871950],[8665234234],[2050446581,6,12,10],[2813462442,12,10,0],[3599412745,10,0],[4485590601,0],[6336069529],[4881083064],[3327267605,0],[4457318819]],
    [[3684650920],[2147483648,10,0],[2259824267,0],[2889883389],[2544006632],[2147483648,0],[2423899905],[1572002120,46,19,12,10],[1589154187,12,10],[1812728035,10],[2013013252],[1741012103],[1854012563,12,10],[2114848522,10],[2147483648,0],[2445252368]],
    [[2031180002],[1755593655,10],[1913648968],[1697546609],[1178075873,12],[1296628487],[1374421493,12],[1512732800],[1319581423],[634007347,7,1],[732002268,1],[1078791020,12],[1177367098],[832741774,46,19],[776333192],[905721901]],
    [[527687149,1],[553968794],[536870912],[441141873,3,7,22,6],[551431487,7,22,6],[609134100,6],[703186205],[572665386,6,52],[655031459,52],[745211086],[640418938],[615288539],[460697673,6],[512545918],[439528232,6],[486478215,52]],
    [[534516984],[481084651],[331150654,7,1,22],[327972271,1],[383158518],[378306791,22],[368401243],[317099523],[254632368,1],[286690828],[294455972,22],[278348090],[248029634],[240418979,2,3,7,1],[376826662,3,7],[526037867,7,6]],
    [[536870912,6],[536870912],[536870912],[381388383,6],[416246447],[293541857,7,1],[285680293,1],[326662444],[330005464],[228383048,1],[253842135],[264341235],[227500304,3,7,22],[274509414,7,22],[264832255],[257697362]],
    [[214861204],[225539071],[194230285,7,1],[180747346],[209550853],[126579935,27,18,2],[146765645,18,2],[209143090,2,1],[330599730],[230294661],[197746712],[137646971,2],[181542492],[134217728],[134217728,18,2,3],[159029686,2,3]],
    [[209097025,3,7],[248155423,7],[236556283],[195866588],[180655484,7],[175797247],[153272507,3],[173262448],[137414424],[134217728,2,3],[144692194,3],[162377553],[134217728],[134126169,3],[134217728],[121823516]],
    [[40964310,30],[51428609,2],[56536077],[46011114,33,18],[43856857,18],[48148026,2],[52596495],[50019956,2],[54093950],[36012009],[20229764,20,42,13,43],[37947735,13],[107273078,27,47,2],[134217728,47,2,53],[134217728,2,23],[160609235,23]],
    [[187857325],[141246961],[145243308,53],[137107857],[130665087],[110260097,2,23],[134217728,23],[134217728],[122453564],[127937147,53],[119330452],[29391235,13],[50650051,27,2],[57938199,2],[64502976],[55596613]],
    [[30862212,43],[31357134],[19320297],[11150494,13],[13764227],[8810822,13],[10680517],[9948087],[6198497,20,42,13],[7763087,13],[8388608],[6052578,13],[7073295],[7069083],[4145537],[3524047]],
    [[2140668,28,14,4,17,5],[8388608,5],[33554432,67],[33554432],[3746539,4,17,5],[11650475,8,5],[83693927,68,47,2,24],[92670861,2,59,24],[115168272,59,24],[134217728,24],[142420063],[134217728],[110897465,24],[134173555],[108382600],[82165825,2,24]],
    [[99378106,24,23],[117670962,23],[134217728],[111372780],[94284432,23],[105014650],[98119167,24],[112509973],[93943372],[37890940,30],[46675601],[7574449,5],[12374840],[5294444],[4341395,17,8,5],[8388608,8,5]],
    [[16444424,5],[361533846,33,47,2,3,25,7,1],[1486774031,25,1],[5962452953,15,0,21],[8254233966,0,21],[11907447604,21],[15105492948],[8589934592],[8589934592,21],[8867815376],[6008711424],[3993800303,15,0],[4906246039,0],[7630884362],[5887491398],[636602633,23,3,25,1]],
    [[2052904684,25,1,10],[66775613113,60],[137438953472,69],[137438953472],[10977064119,10,0],[34359738368,70],[42462968275],[26946363352],[2147483648,0],[2502826529],[1934206304,25,1],[26095746914,0,21,60],[2658778737080,71],[7809853305013],[77725735111],[33237704784]],
    [[8589934592,0],[16123361675],[1040383666,1],[2147483648,10,0],[2147483648,0],[2813307232],[2437000197],[957986775],[736036034,3,25,7,6],[2081438814,25,7,6,19],[12265328146,15,0],[23405271676,0],[124414210078],[27306079333],[8589934592,15,0],[10859163005,0]],
    [[26360880496],[13030976754],[2872142132,19,15,0],[4250171927,15,0],[5089592574,0],[7399220157],[5937854647],[3232407171,0],[4312014530],[3771140347],[2198474780,15,0],[2403525012,0],[3092551878],[2804111766],[1175663514,7,6,19],[2147483648,6,10,15,0]],
    [[3411275967,10,15,0],[4399839381,15,0],[5533582252,0],[8589934592],[6640293807],[4055492443,0],[5999608495],[4866588302],[2147483648,15,0],[2251206739,0],[3017804479],[2701447277],[2147483648,0],[2588971668],[2352614786],[1584767695,19,10]],
    [[1930055838,10],[2147483648,15,0],[2147483648,0],[2466870582],[2279807580],[1735748607],[1355572078],[942047285,6],[1253091377],[877922326,19],[974501821],[529716986,25,7,1],[578368711,7,1],[664026535,1],[1021470240],[775284868,19]],
    [[849645909],[536870912,1],[629470900],[556206289],[442880165,7,1],[467137040,1],[536870912],[536870912],[363589535,1],[449767429],[429767343],[13288309],[6628326,5],[9243033],[6049208],[3009749,5]],
    [[3933634],[2569980],[1352082,14,4,17],[2043688,4,17],[3246725,17,8,20],[5776591,8,20],[9563253,20],[15255694],[7457408],[4702893,20],[5759791],[3717679],[2198724],[2097152,17,8],[2678500,8,20],[3597437,20]],
    [[4184835],[2991095],[2422094],[1751353],[1275659,4,17],[2023017,17,8],[2121747,8],[2552084],[2097152],[1540789],[1512470,17,8],[1822285,8],[2097152],[1719108],[1177511],[368619,26,54,11,9]],
    [[524288,11,9,14,4],[923104,9,14,4],[1775992,14,4,5],[2097152,4,5],[3571415,8,5,35],[4719623,5,35,13],[6404446,35,13],[7572615,13],[8388608],[7188479],[5324967,13],[5856015],[5132118],[4459085,35,13],[4995641,13],[5460170]],
    [[4825527],[3907557],[2377647],[2363937,8,5],[2817668,5],[3342653,35],[3635348],[2722694],[2007887],[1091175,4],[1540159,8],[1720685],[1262140,8],[1380861],[695110,14,4],[807500,4]],
    [[1145415,8],[1260124],[961627],[536863,4],[717730],[640968],[414928,11,9],[627251,9,14,4],[1030955,14,4],[1299134,4,5],[2072507,8,5],[2097152,5],[2339665],[2097152],[1445697],[1539963,8,5]],
    [[1754714,5],[1980733],[1711343],[717346,4],[997264],[854991],[524288,14,4],[524288,4],[745184],[648432],[524288,9,55,14,4],[683855,55,14,4],[808087,14,4,36],[934027,4,36],[1279679,36,8],[1459642,8,5]],
    [[1620798,5],[1781769],[1588916],[1401883,5],[1520713],[1043592],[1081704,36,8],[1207552,8],[1315786,5],[1419926],[1167750],[888820],[771939,4],[1026549],[895127],[568917,14,4]],
    [[628588,4],[814755,36],[884161],[729722],[550759,4],[704198],[639764],[478802,55],[524288,14,4],[524288,4],[646216],[583318],[263693,11,9,28],[396125,9,28],[498947,28],[496868]],
    [[379235],[315656,28],[288231],[254803],[195763,11,9],[300875,9],[370458],[231060],[292083,9,28],[344417,28],[323448],[269109],[235456],[180209,48,11],[294936,11],[456686,72]],
    [[440527],[250723],[131072,26,54,11],[150878,11],[204606],[131072,11],[162358],[172811],[131072,11],[149561],[104582,16,48,31,26],[143634,48,31,11],[208177,31,11,9],[219859,11,9],[347734,9],[444153]],
    [[265391],[296981,9,61],[351249,61],[397885],[329649],[239273],[137997,11],[198638,9],[226757],[193573,9],[215250],[131072,31,26,54,11],[128237,26],[131072,11],[163584,9],[182190]],
    [[131072,11],[164881,9],[180351],[127423],[143592],[95273,26],[109321],[117886],[97660,48,31],[123746,31],[115671],[88157],[80662],[41526,56,37,16],[62217,37,16],[101728,16,49,26]],
    [[151965,49,11],[216533,11,9],[341104,9],[433393],[260560],[222152,9],[257922],[127098,26],[131072,11],[162102,9],[180353],[117907],[93657,49],[114744],[56057,16],[80363,49]],
    [[95407],[53516],[39346,37,16],[48969,16],[62093],[47396],[37274,16],[44421],[36356],[20994,38,56],[22808,56],[27905],[24257,16],[27094],[15284],[13124,62,39,38]],
    [[20548,39,37],[32768,37,16],[33986,16],[41616],[33034],[23572,16],[27006],[16969,38],[17251],[12571],[10143,39],[12985],[10114,38],[9268],[8192],[4938,32]],
    [[7495,73,39,63],[8192,39,38],[8192],[7963],[8192,63],[7867],[6907],[2954,57,62],[3481],[2683],[2806],[1375,64],[1758,32],[2000],[1292],[627,29,40]],
    [[2029,40,32,57],[2515,32],[3043],[2048,57],[2073],[2048],[747],[854,65,40],[849,40],[1028,74],[1164],[1000],[512,40],[512],[512],[473,29,41]],
    [[677,41,64],[1054,50,66],[1463,66,32],[1668,32],[1845],[1598],[1156],[743],[520,50],[624],[325,29],[512],[464,65],[439],[189,75,29],[268,29,41]],
    [[453,41],[512,50],[590],[340,50],[393],[289],[152,29],[222,41],[259],[128,29],[165],[174]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_6 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<46 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_4 : ¬∃z∈([(92671,{3,11,31,61,79,157,313,1447,1951,40063,92671}),(127423,{3,11,31,61,79,157,313,1447,1951,40063,127423}),(131071,{3,11,31,61,79,157,313,1447,1951,40063,131071}),(249727,{3,11,31,61,79,157,313,1447,1951,40063,249727}),(370687,{3,11,31,61,79,157,313,1447,1951,40063,370687}),(524287,{3,11,31,61,79,157,313,1447,1951,40063,524287}),(63667,{3,11,31,61,79,157,313,1447,1951,63667}),(85843,{3,11,31,61,79,157,313,1447,1951,85843}),(92671,{3,11,31,61,79,157,313,1447,1951,92671}),(127423,{3,11,31,61,79,157,313,1447,1951,127423}),(131071,{3,11,31,61,79,157,313,1447,1951,131071}),(220351,{3,11,31,61,79,157,313,1447,1951,220351}),(2503,{3,11,31,61,79,157,313,1447,2503}),(2683,{3,11,31,61,79,157,313,1447,2683}),(5791,{3,11,31,61,79,157,313,1447,5791}),(7963,{3,11,31,61,79,157,313,1447,7963}),(1951,{3,11,31,61,79,157,313,1951}),(2503,{3,11,31,61,79,157,313,2503}),(2683,{3,11,31,61,79,157,313,2683}),(5791,{3,11,31,61,79,157,313,5791}),(7963,{3,11,31,61,79,157,313,7963}),(487,{3,11,31,61,79,157,487}),(1447,{3,11,31,61,79,157,1447}),(1951,{3,11,31,61,79,157,1951}),(487,{3,11,31,61,79,487}),(631,{3,11,31,61,79,631}),(109,{3,11,31,61,109}),(127,{3,11,31,61,127}),(439,{3,11,31,61,439}),(487,{3,11,31,61,487}),(79,{3,11,31,79}),(109,{3,11,31,109}),(127,{3,11,31,127}),(43,{3,11,43}),(79,{3,11,79}),(109,{3,11,109}),(127,{3,11,127}),(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[2147483647,524287,2045763583,2890839751,131071,1048573,4194271,738197503,8182546303,249727,1518270463,6073286143,1073733343,160183,225539071,43951951,1518321151,451078141,189759487,12146163703,5128063,67108351,127860223,12144607231,1762771,3995647,92671,463769287,738196051,2087691583,63667,741343,379518967,2965471,16777183,370687,23167,94891903,130480723,31231,509623,1281463,47439871,33554167,3525541,741373,63926143,1043136511,7963,20023,42943,46327,11861887,220351,63703,1221463,5791,3524047,41007103,29687821777,22502002687,536866807,499711,88327,127423,40063,343423,15607,499423,2562943,32619091,343543,3623287,2503,254803,14096191,45004004671,57738002431,388624362193]
  let chunks : List (List (ℕ×List ℕ)) := ([[[798179,4,9,1],[2097152,9,1,24],[6098740,1,24,33,6,20],[35394174,33,6,20,52,34],[186431441,34,15,21,22,38],[711352433,21,22,38,27],[2402491426,27,61,28,7,47,16,2,29,0],[3268828887,61,28,7,16,2,29,0],[6635773007,28,7,16,2,29,0],[13973097893,16,2,0],[81617766550],[34359738368],[38036885352],[16767655042,16,2,0],[97939189939],[41049195506]],
    [[44375991449],[8589934592,2,0],[13002810959,0],[30620095149],[14798667507],[8589934592,29,0],[9070281582,0],[18843028105],[12546621084],[7522291370,0],[10660456562],[8724626012],[4317070100,16,2,0],[6032223025,2,0],[8554696046,0],[12432375766]],
    [[8589934592],[5471744263,0],[8589934592],[6483947088],[5180478160,16,2,0],[7238655996,2,0],[8589934592,0],[14504398354],[9628349218],[6566083543,0],[8621503793],[7564594045],[3983511816,2,0],[4755107436,0],[6802916120],[5497189289]],
    [[3770947051,29,0],[3699283033,0],[5362972138],[5153570534],[3132791295,0],[4401440304],[4367659297],[3531229599,28,7,47,16,2,29,0,3],[4597752250,16,2,0,3],[6149592518,2,0,3],[8204938764,0],[11121641770],[8589934592,3],[8589934592],[6228866404],[5657292651,0]],
    [[8456686854],[6528907634,3],[6672636979],[4416862131],[5364038815,16,2,0,3],[7174514807,2,0,3],[8589934592,0],[12710420833],[9155283978,3],[9987840461],[7474627279],[6600166468,0],[8589934592],[7461599453,3],[7784731608],[5300228320]],
    [[3992046015,16,2,0],[5112136446,2,0],[6456680528,0],[8589934592],[7440104900],[4767272978,0],[6824271422],[5511125197],[4234721558,2,0,3],[4969495374,0],[6804091850],[5633126051,3],[5612525018],[4053941421],[4027838534,29,0],[4004255612,0]],
    [[5531081844],[5315352645],[3442709437,0,3],[4635814652,3],[4487583106],[3185011111],[4572782916,3],[4440154915],[3316103937],[2682984950,16,2,0],[3146296336,2,0,3],[3608812913,0],[4895906267],[4181167721,3],[3996767070],[2890839751]],
    [[3012187805,0],[3979359565],[3493912649,3],[3277749219],[3130147244,16,2,0,3],[3670676494,2,0,3],[4210278357,0],[5595316234],[4778473593,3],[4662890777],[3460117208],[3514216755,0],[4547836058],[3993040372,3],[3824037972],[2907883486]],
    [[2464755656,16,2,0],[2850346426,2,0],[3224766603,0],[4300364153],[3738963426],[2739837542,0],[3576756807],[3179667948],[2708631429,2,0],[2991550895,0],[3796700407],[3402083351,3],[3213160856],[2622474707,29,0],[2469404555,0],[3186300883]],
    [[3283527866],[2243709435,0],[2867310210],[2984171149,3],[2890839751],[1180460291,38,27,28,7,47],[2288525408,27,0],[3239069309,0],[4577278253],[2930163826],[1236662594,28,7],[1197765117],[1437317681],[1142299389],[1332682282],[1100802983]],
    [[998597483,27],[1014136115],[684752635],[229259156,21],[320502236],[232583814,22,38],[267316811,38],[268406257],[228443555],[208105442,38],[201309783],[177960583],[89101091,52,34,43,15],[156276003,34,43,15,22],[466972823,43,15,22,27],[2584712272,27,28,7,47,12,2,0]],
    [[3680734249,28,7,12,2,0],[5247786329,12,2,0],[8589934592,2,0,11],[13380523810,0,11],[34564478921,11],[65745598911],[17161507525],[15574127635,11],[19806780214],[9332585486],[7058406567,0,11],[9892635716,11],[11446361965],[7986615403],[8333888334,11],[8589934592]],
    [[6297334789,12,2,0,11],[9707382301,2,0,11],[16056571325,0,11],[40324915920,11],[76702078996],[20593714859],[18169752741,11],[23107808622],[11199074735],[8470071951,0,11],[11541382984,11],[13354055019],[8589934592],[8589934592,11],[9107552638],[6892936701]],
    [[5152671195,2,0],[6521476477,0,11],[8589934592,11],[9512861401],[7162389145],[7513842154,11],[8242215884],[4329935239,0],[6071796173],[5009737166],[2954347981,12,2,0,3],[3833277949,2,0,3],[4542589658,0],[6433812623,11],[6960505454],[5253640659,3]],
    [[5174870790],[3591231951],[3358527038,0],[4505470515],[3893053748,3],[3692048217],[2890839751],[3446737050,12,2,0,3],[4472153801,2,0,3],[5299682589,0],[7352919708,11],[7954852838],[6004154749,3],[6037342318],[4309474218],[3918278623,0]],
    [[5149104745],[4449200987,3],[4307386055],[3229372338],[2691900950,12,2,0],[3402820444,2,0],[3950394424,0],[5443213521],[4573930070],[3023430613,0],[3996186494],[3506877831],[3121423118,2,0,3],[3503224141,0],[4531733985],[3980621927,3]],
    [[3811025238],[2899101520],[2841111688,0],[3585846153],[3231799395,3],[3040251569],[1050864952,27],[1079573158],[536870912,27],[536870912],[463769287],[234182110,15,22],[324057931],[269430284],[179552090],[171224393]],
    [[134217728,43,15,22],[165716972,15,22],[194397242],[182623746],[134217728],[134217728],[109957135,15],[114755420],[89303800],[69811530,52,34,15,21],[120444275,34,15,21],[190747721,15,21,22],[236951599,21],[335739663],[239340389,22],[276280945]],
    [[213498173],[128363927,21],[134217728],[134217728,22],[134217728],[99336446,15,21],[101537393,21],[116186990],[111081220],[67496187,21],[73670909],[75415324],[44981118,34,15],[55635709,15],[52428114],[43951951]],
    [[41674039],[7141169,33,44,6],[8388608,44,6],[9544780,6],[12356774],[9149825],[8388608,6],[8722295],[8388608],[7360135,6,20],[8388608,20],[8388608],[8360041],[6939629,20],[7821698],[6769663]],
    [[3444345,5,24,33],[4500223,24,33,25,6],[4717596,33,44,25,6],[5438590,44,25,6],[6240867,25,6],[7174727,6],[8367518],[7124243],[6134399,6],[6985836],[6097457],[5309678,25,6],[5970886,6],[6774565],[5935881],[5232415,6]],
    [[5839485],[5205513],[5047332,25,6],[5547916,6,20],[6126781,20],[6698422],[6012545],[5521981,20],[5982096],[4893933,6],[5338897,20],[5767823],[4873741],[3431174,33],[3797312,44],[4171757,25]],
    [[4569316,6],[5025560],[3755950],[2097152],[1173137,1],[1813564,5,24],[2097152,24],[1962384],[1762771],[1129819,5],[1241273],[524288,4,9,1],[1275176,9,1],[2097152,1],[3995702,5],[5854942,6,20]],
    [[6625697,20],[7425169],[6470589],[2022004,5],[2097152],[697648,1],[1046051],[737239],[764824,9,35,1],[1026911,35,1],[1335136,1,45],[1977262,45,5,24],[2097152,5,24],[2392812,24],[2271192],[2097152]],
    [[2097152,24],[2097152],[1842410],[1570886],[1431759,5],[1586490],[923631,1,45],[1262984,45,5],[1437960,5],[1594109],[1381872],[1030630],[1015777],[524288,35,1],[601784,1],[815776,45]],
    [[898132],[689354],[524288,1],[641222],[560435],[282870,26,4,9],[457385,4,9],[706571,9,1],[985367,1],[1456106,5],[1646660],[979950],[524288,1],[630097],[484212,9,35],[524288,35,1]],
    [[548197,1],[734652],[630519],[524288,1],[590011],[329528],[247379,26,4],[371260,4],[549138,1],[736060],[404701,35],[454300],[301229,4,53,9],[469339,53,9],[475518,9],[524288,1]],
    [[618253],[524288,1],[584606],[279144,9],[324481],[342549],[221360,4],[350744,9],[408055],[330045,53,9],[314263,9],[359504],[370893,35],[404631],[220351],[71528,48,49,36,39,50,30]],
    [[254771,39,54,4],[2097152,1],[3522471,5],[5304364],[509455,4,62],[808722,62,40,1],[964876,40,1],[1190221,1],[1847732,5],[2097152],[1418996,5],[1599359],[961266,1],[1412495,5,55],[1591105,55],[1487379]],
    [[1302607],[1147465,5],[1262605,55],[1221463],[524288,40,1],[524288,1],[708021],[621655],[420675],[111277,36,39,50,30,63,26],[156572,39,50,30,4],[313977,30,4,13],[495574,4,13],[780942,13,1,31],[1523877,1,31,41],[2097152,31,5,41]],
    [[2740451,5,41],[3503480,41],[4537191,6],[4986728],[3334737],[2513580,41],[3004725],[2425523],[1918168,41],[2097152],[1729550],[1101150,31,5],[1256703,5],[1396141],[1206755],[872894]],
    [[563713,1],[814049,31],[914463],[495457,13],[538871,1],[687574],[390524],[197132,4,13],[303466,13],[374395,71],[420187],[232970],[166107,4,13],[246716,13],[291634],[190845]],
    [[213375,13],[240019],[133310,30,26,64,4],[134892,26,4],[164894,4,13],[244579,13],[288653],[189246],[193509,13],[220097],[155709,4],[212040,13],[238330],[131072,4],[167966,13],[187641]],
    [[178084,13],[196268],[120157,26],[131072,4],[153079],[107876,63,26],[95484],[126246],[101854],[126462],[103474,39,50,30],[131072,30,4],[131072,4],[171073],[161810],[109056]],
    [[98843],[92775,30,26],[86880],[103096],[68658],[64464],[48020,56,36,65],[524288,4,66,1],[1288308,66,1],[2061743,1],[2988196,5],[3918849,72],[3623287],[2049610,5],[2097152],[641042,1]],
    [[945865],[741609],[64811,65],[81238],[56482],[32768,39],[32768],[23188],[15409,73,56,48],[32768,56,48,67,49,36],[68700,48,67,49,36,51],[215321,51,54,4],[513860,54,4,9],[1922021,9,40,1],[6499805],[2444287,1]],
    [[7322855,5,25],[14703028,25],[23263405],[8388608],[3004970,5],[4212045,25],[4708383],[817623,9,1],[1215625,1],[1899074,5],[2097152],[1162427,5],[1280744],[524288,1],[716934],[372853,4,9]],
    [[551928,9,40,1],[708519,40,1],[822930,1],[1171376,5],[1291616],[983075],[618962,1],[842181],[740240],[458405],[338702,9],[391848],[122717,49,36,51,26],[205281,36,51,26,64,4,13],[1016117,4,13,74,68,1,31],[3653129,68,1,31,69,57]],
    [[8388608,31,69,57,6],[44622793,57,6,75,70,58],[1636392660,18,10],[5294053192,10,0],[8128312175,0],[11689743727],[8431403443],[1834068673],[253891713,70,43,58,42,46,37,18,14],[536870912,42,46,18],[9721380553,0],[21314417722],[1939769757,18],[8589934592,0,8],[16451125804,8],[19762129327]],
    [[9320678189],[643978262],[554204964,42,46,37,18,14],[7402555719,7,12,10,0],[22712422956,0],[109232019922,59],[127006032321],[12609461903,10,0],[34359738368,19,60],[43450675523,60],[43152788638],[34359738368],[28806287039,60],[27176096032],[9801102496,0],[18452840819,19]],
    [[20699028447],[9877693367],[1996809510,18,14,7,12,10],[6713302009,7,12,10,0],[17271669671,10,0,8],[118088356613,8,19],[10434002132416],[336518980111],[47521787288,8,59],[81211033805,59],[86513595623],[45991484039],[20958207982],[10732488097,10,0,8],[26117826982,0,8,19],[185063938835,76,77]],
    [[224595929788],[205726342792],[34359738368,19],[37453412129],[31819623285],[21457938678,8],[26403743837],[12049534129],[8628213156,0,8],[15133091151,8,19],[17436496479,19],[19428710731],[16611405760],[9459433736],[8839672320,8],[9578820836]],
    [[3811697431,17,12,10,0],[14958264010,10,0,8,23],[132685445182,23,19],[741357242020],[740777767716,78],[732188619042],[44717868332,8,23],[82114300955,23],[149686424171],[64513343003],[18304443684,23],[21552915353],[17059440340],[5909560688,10,0],[8589934592,0,8],[14461278120,8,23,19]],
    [[16958953617,23,19],[19192330672,19],[22102735236],[19192006791],[16054347205,19],[18041570217],[16054120575],[8589934592],[8589934592,8],[8783262010],[5089423937,0],[8004281605],[5561112019],[2147483648,12,10,0],[2515014789,10,0],[2917791561,0]],
    [[3838731333],[3251517092],[2379050337,0],[3057858052],[2673279925],[2147483648,10,0],[2194847373,0],[2799054330],[2473352522],[2147483648,0],[2359675493],[1079687013,18,14,7,12],[2053211246,14,7,12],[4067653743,17,12,0],[19863207681,0],[116205101210]],
    [[6548403603,0],[9067807247],[6021803778],[2167007581,12,0],[2605150214,0],[3381153298],[2760291038],[2147483648,0],[2547654780],[1496891589,17,12],[2147483648,12,0],[2183402448,0],[2916623645],[2378273835],[1739378309],[1229548376,12]],
    [[1359257218],[1178434397],[732475066,14],[836890911,17],[1027529797],[580759978,17],[666581940],[524516198,42,46,37,18],[2003384953,32,7,10],[2725609006,7,10,0],[3936962979,10,0],[5022201098,0],[7277531223],[5421369201],[3205092594,0],[4270401438]],
    [[3555984993],[2147483648,10,0],[2388390036,0],[3071088877],[2683386521],[2147483648,0],[2367546459],[1050224796,37,18,7],[6199768269,7,0],[14237583289,0,8,23],[34359738368,8,23],[43688473695,23],[58796458098],[38854251697],[16652134820,23],[18800312873]],
    [[15779121830],[8589934592,8],[8697715560],[1949223867,7,10],[2147483648,10,0],[2311809477,0],[2962914126],[2600431421],[2147483648,0],[2302734256],[1191483966],[725914585,18],[1065620769,7],[1211339254],[550475163],[458278873,46,37,14,32]],
    [[814507521,37,14,32,7],[2289089065,14,32,7,0],[9342538584,0,8],[19844170342,8],[24870453239],[10546726023],[4602381890,7,0],[8589934592,0,8],[13346454405,8],[15106451085],[8618103775],[6536911233],[3086730201,0],[4091237308],[2930955874],[970967358,32,17]],
    [[1304785841,17],[1835811555,10],[2088320063],[1237302706],[991906494,7],[1116979023],[896983135],[604912669,14,32],[649192453,32,17],[783156601,17],[947694153],[758331681],[697566545],[459746695,32,17],[523116695,17],[536870912]],
    [[511922753],[509553813],[379492330,37,18,14],[536870912,18,14],[599879771,14],[642253049,17],[748879895],[536870912,17],[536967391],[455384402,14],[456255539,17],[507597945],[367817839],[326744550,18,14],[381483927,14],[370064896]],
    [[309673109],[285752278,14],[266236469],[233478899],[50510225,42],[56528985],[41970257,58],[46755638],[49072761,42],[53701961],[10339555,6],[13012769],[8388608,6],[9722114],[9143920]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_5 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<53 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_3 : ¬∃z∈([(79,{3,11,31,43,79}),(127,{3,11,31,43,127}),(619,{3,11,31,43,619}),(61,{3,11,31,61}),(79,{3,11,31,79}),(109,{3,11,31,109}),(127,{3,11,31,127}),(43,{3,11,43}),(79,{3,11,79}),(109,{3,11,109}),(127,{3,11,127}),(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[524287,131071,1048573,1470151,16777183,4194271,5791,63667,5128063,1447,1284223,92671,1994623,23167,7963,2588671,15583,2147483647,741343,80263,3995647,5722111,7927,370687,741373,1951,33554167,249727,10987903,2683,342847,27763,1826113,881407,10111,85711,127423,15607,3623287,991,5503,7933,487,254803,47439871,248047633,85843,509623,11861887,631,13903,11767057,63703,444883,15493,268181191,1518321151,3967,1279,127,28597,46327,1470913,16759153,379518967,20707327,57193,499423,2503,220351,28204927,255721471,4290899071,4091543551,127860223,2965471,619,859,1237,79,109,439,157,54169351,23534113,9772141,189759487,16180561,313,40063,1446362143,56409853,14502541,94891903,2825047,463769287,993718567]
  let chunks : List (List (ℕ×List ℕ)) := ([[[2706,49,39,9],[4733,39,9,57],[8192,9,40,6,22],[14525,40,6,22],[19732,6,22],[29929,22],[36146],[26271,13],[29631],[19387,22],[25662],[17783],[8350,6,22],[9757,22],[11126],[9333]],
    [[8288,22],[9255],[8192],[7031,57,40,6],[8192,40,6,41],[8192,6,41],[9169,41],[10367],[8793],[8192,41],[8724],[8192],[8061,6],[8192],[8003],[5374]],
    [[3721,9],[5007],[3327],[1637,76,77,39,58,9],[1749,78,9],[2037,9],[2048],[1990],[1621,39,9],[1938,9],[2048],[1826],[1898,58,9],[2048,9],[2048],[2048]],
    [[1832,9],[2048],[1807],[619],[512,79,80,59,81,42],[1073,59,82,42,49],[4647,42,49,9,25,29],[14889,9,6,14,34,50],[65285,6,14,34,50,16,13,60,7],[423872,61,7,19,35,1,43,30],[1089268,35,1,30,0],[14479397,10,3,15,51],[7892822394,17],[12347930456],[103239482,83],[101644763]],
    [[32858206,51],[33554432,84],[33554432],[13208873],[3138987,30,0,10,3,15],[7775602,10,3,15,5],[9682142,5],[12587976],[8839326,15,5],[13422648,5],[19739866],[11199619],[8419804,5],[10111300],[8388608],[6267905,2,10,3,15,5,21]],
    [[8568835,10,3,15,5,21],[12861134,5],[16468059],[11794145,15,5],[17484021,5],[24897267],[14758448],[10803999,5,21],[12877132,21,51],[13111659],[12094722],[10718340],[9823115,21,85],[9628276],[9772141],[8388608]],
    [[7891741,5],[8388608],[7476695,15,5],[8388608,5],[9234906],[8388608],[7385563,5,21],[8298892,21],[7985364],[7029425],[6913637,21],[6543566],[5887482],[3259668],[3174742,15],[3536134]],
    [[3436647],[1234595,0],[1937836,2,10,3],[2097152,10,3],[2097152],[2097152],[1847133],[1814133],[1536904,2,10,3],[1716623,10,3],[1626707],[1605277],[1440482],[1470151],[591877,19,1,0],[1803238,0]],
    [[2776237,2],[3775977],[1295057,0,10],[1902522,2,10,62],[2097152,10,62],[2097152],[2096024],[1823716],[1796729],[1284223],[800637],[524288,35,1,43,30,0],[943840,1,0],[5209745,0,5],[34541741,5,63,4],[110106548,63,4,26,44]],
    [[151331110,4,26],[937518397],[275651368],[181421280,26,44],[330197982,44,86,45],[616856538,45,64],[648424916,64],[782039884],[713497667],[386199738,45],[369815363],[309498354],[266281592,45],[248047633],[134217728,44],[160283642]],
    [[134217728],[34753974,4],[43834248],[41695476],[5948630],[1522379,2],[1780947],[958954,43,30,0],[1164274,0],[1795951,2],[2094965],[1042004,0],[1560562,2],[1781509],[1319972,2],[1450385]],
    [[524288,0],[698758],[524288,0],[652786],[658050],[524288,1,0],[901879,0],[1228264,2],[1340415,10],[1284223],[630662],[560615,43,30,0],[570126,0],[731428],[544074,0],[694841]],
    [[693685],[410074],[393799],[132619,16,52,19,1],[644102,52,19,1,0],[8555158,10,3,12,15],[20502049],[16370512,12,15],[134217728],[47214282],[14980425,15],[33554432,87],[33554432],[12778132],[2097152,0,12],[4480136,2,12]],
    [[7822285,12],[9566887],[5777917],[2198964],[1519742,0,10,3],[2097152,2,10,3,12],[2292100,10,3,12],[2251721,12],[2485548],[2210867,12],[2435862],[2497062],[2097152,12],[2097152],[2097152,12],[2097152]],
    [[2134060],[1405008],[1470151],[881177],[167486,19,1],[169321,1],[252409],[230427],[131072,1],[180780],[177057],[131072,16,13,7,35,11,36,1],[316543,13,7,11,36,1],[31718626,21,65],[36952024,65],[44978369]],
    [[33554432],[450390,11,1,23],[636792,1,0],[1486196,0],[2097152,2,12],[2227113,12],[2420129],[2097152],[869794],[636095,23,0],[742234,0,24],[981763,24],[1084328,2],[1170809],[809795],[825581]],
    [[512682],[442498,1],[588708,53,0],[557281,0],[713348],[731477],[332649,1],[524288,0],[564141],[462349,23,53],[507569,53],[473659],[444883],[203680,7,35,1],[231431,1],[337268]],
    [[211645,1],[302881],[272976],[131072,11,1],[132306,1],[176593],[152393],[131072,11,1],[131072,1],[166684],[144957],[131451,1],[167345],[129760],[148226],[89377,16,13]],
    [[154125,13,11,1],[460435,1],[652857,0],[849855,18],[925651],[184872,1],[258274],[209596],[131072,1],[153336],[100301,13,60,7,19,11],[131072,7,19,1],[131072,19,1],[131072,1],[172867],[170681]],
    [[131072,1],[163145],[162766],[118103,66,7],[131072,7,1],[131072,1],[163886],[156404],[116000],[96216,19,11],[87456],[107362],[93300,11],[103745],[110244],[85320,7,19]],
    [[80039],[80263],[67185,66,7],[76128,7],[69174],[63667],[63667],[18948,14,34,50,16],[19695,34,16],[24459,16],[29013],[22544],[22455,16],[25519,13],[28098],[17813,16]],
    [[20112],[21085],[14697,34],[17197,16],[19330],[16971,16],[18665],[13903],[9422,9,25,29,6,14],[20587,25,29,6,14,54],[86247,14,37,13,31,7,46],[325424,52,1,27],[524288,1,27,47,0],[1026202,27,47,0],[1560622,47,0,3],[2095335,0,3,32]],
    [[2861497,2,3,32],[3554321,3,32],[3682489],[3538512],[2848772],[2761838],[1981451],[1930726],[2097152,2,3,32],[2372439,3,32],[2298455],[2241529],[2097152],[2097152],[1470151],[1233125,0]],
    [[1789361,2,3],[2037743,3,32],[1938565],[1897913],[1679773],[1430578,2],[1585041,3],[1471963],[652799,47,0],[748703,0],[1048119],[894767],[576011,0],[776526],[689035],[519486,27]],
    [[524288,0],[651781],[374184],[131072,13,31,7,11,36,1],[244567,31,7,1],[576719,1,67,0],[1235831,67,0,18],[1556873,0,18,3],[2097152,18,2,3],[2534215,2,3],[3062977,3],[3084425],[2477194],[2365017,3],[2290332],[2097152]],
    [[1887131,3],[1760980],[1470151],[1794247,18,2,3],[2097152,2,3],[2129918,3],[2097152],[2078421],[2044082,3],[1945260],[1684798],[1435207],[652011,0],[893533,18],[993301],[777598,18]],
    [[852077],[299762,1],[466374],[337863],[177899,11,1],[220163,1],[317531],[247003],[131072,11,1],[152131,1],[206528],[174180],[147349,1],[189676],[131072,1],[156346]],
    [[165483],[125037,31,7,46],[131072,1],[172687],[124587],[118592],[96977,11],[108312],[81019],[85843],[35854,6,13],[94120,61],[118117],[42418],[29253,54,31],[28929,31]],
    [[27763],[27763],[21867,54],[20368],[19292],[15763,6,14,37],[20386,14,37],[21595,37],[25063],[22876],[15730,37],[17493],[17211],[11098,6],[13729],[10899,14]],
    [[10252],[8710],[6344,25,29,6],[8192,6,14],[8192],[7977],[6584,6],[7428],[6981],[5797,6],[6325],[4526],[2454,88,42,9,25],[8611,9,25,68,29,6,14],[21251,25,68,29,6,14],[227334,13,89,7,46,11,36,1,69]],
    [[1954734,69,27,0,18,33],[4847108,0,18,20],[127559979,4,70],[281265938,70,71,55],[2147483648,71,55,90,17],[7008062118,17,72],[9810324104,72],[10099482056],[6700860041],[4973236667,17,73],[8589934592,73],[8617146206],[5864226377],[2147483648,17],[2392126137],[2463169793]],
    [[316025300,55],[286592344],[268181191],[167494359,91],[238230780],[14040326,20],[25037947],[5713485],[4578110,0,18,33,38],[22011150,38,92,4],[33554432,4],[36148552],[20998486,4],[24002686],[24713047],[9061038,33,38]],
    [[151239135,93,74],[188866085,74],[231635541],[177480710],[9666110],[7620799],[4192180],[2802873,18,33,2],[4092184,33,2,38,20],[5562136,2,20],[8989451,20],[11599008],[6461625],[6064456,38,20],[5872851,20],[6884785]],
    [[6942554],[3764455],[4474028],[3177859,2],[4559763,20],[5147147],[3606154],[2097152,33],[2159116],[2009425],[524288,7,46,11,36,1,27,23,0],[1050872,1,27,23,0],[8388608,94,20,5,8],[8388608,5,8],[10928784,8],[14897399]],
    [[10316898],[9309805,5,8],[11965789,8],[15607672],[11374870],[9208203,8],[11223561],[8854234],[2097152,23,0],[4033160,0,24],[29033728,8,4],[46194316,4],[63746202],[33554432],[8860048,8],[11300644]],
    [[3605038,2],[5493843,8],[6153036],[1627659,0,24],[2450638,24,2],[3660694,2],[5624151,20,8],[6545471,8],[7503178],[6316956],[3198062],[2097152],[1752733,2],[2097152],[685506,11,1,23,0],[4097726,0,75]],
    [[31931249,75,8,28,48,4],[167287352,4],[2147483648,95,96,56,17],[2457706498,56,17],[3081135832,17],[4693108702],[3584992660],[2147483648,56,17],[2147483648,17],[3048123268],[2538503124],[2147483648,17],[2799141739],[2426374427],[53989065,28,48,4],[106141877,48,4]],
    [[374900932],[194656416],[99089292,4],[172181867],[79606468],[34575887,48,4],[48800653,4],[68818137],[43551324],[33792408,4],[42315558],[33554432],[4953291],[2097152,23,0],[4139086,0,24],[15446736,5,8,28]],
    [[22286492,8,28,4],[33554432,28,4,26],[37560633,4,26],[46175394,26],[52156653],[41424896],[34198962,26],[37373248],[33554432],[26819623,4],[30941486],[25060668],[20623596,28,4],[24447456,4],[27826483],[22977368]],
    [[17496435,4],[19161700],[8388608,5,8],[9116224,8],[11087212,28],[12331508],[8769157],[3742594,2],[5327046,5,8],[5957596,8],[6596198],[5831895],[891611,0,24],[1415392,24,2],[1749374,2],[2097152]],
    [[1636259],[1049362],[1024289]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_4 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<41 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_2 : ¬∃z∈([(524287,{3,11,31,43,61,5503,5791,81919,131071,370687,524287}),(655351,{3,11,31,43,61,5503,5791,81919,131071,370687,655351}),(741373,{3,11,31,43,61,5503,5791,81919,131071,370687,741373}),(499711,{3,11,31,43,61,5503,5791,81919,131071,499711}),(524287,{3,11,31,43,61,5503,5791,81919,131071,524287}),(655351,{3,11,31,43,61,5503,5791,81919,131071,655351}),(370687,{3,11,31,43,61,5503,5791,81919,370687}),(499711,{3,11,31,43,61,5503,5791,81919,499711}),(524287,{3,11,31,43,61,5503,5791,81919,524287}),(655351,{3,11,31,43,61,5503,5791,81919,655351}),(88327,{3,11,31,43,61,5503,5791,88327}),(92671,{3,11,31,43,61,5503,5791,92671}),(110059,{3,11,31,43,61,5503,5791,110059}),(131071,{3,11,31,43,61,5503,5791,131071}),(370687,{3,11,31,43,61,5503,5791,370687}),(440239,{3,11,31,43,61,5503,5791,440239}),(14479,{3,11,31,43,61,5503,14479}),(20479,{3,11,31,43,61,5503,20479}),(23167,{3,11,31,43,61,5503,23167}),(31231,{3,11,31,43,61,5503,31231}),(5791,{3,11,31,43,61,5791}),(13759,{3,11,31,43,61,13759}),(14479,{3,11,31,43,61,14479}),(20479,{3,11,31,43,61,20479}),(20983,{3,11,31,43,61,20983}),(23167,{3,11,31,43,61,23167}),(31231,{3,11,31,43,61,31231}),(79,{3,11,31,43,79}),(127,{3,11,31,43,127}),(619,{3,11,31,43,619}),(61,{3,11,31,61}),(79,{3,11,31,79}),(109,{3,11,31,109}),(127,{3,11,31,127}),(43,{3,11,43}),(79,{3,11,79}),(109,{3,11,109}),(127,{3,11,127}),(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[2885156863,2147483647,1048573,5368643551,8159551237,524287,4194271,47439871,2147477503,741373,131071,33554167,63963007,16777183,31231,46327,12144607231,499711,7995391,2965471,23167,16374560767,127926013,1310719,655351,5242807,189759487,92671,10485613,255852511,32749121311,536866807,511705021,1023410041,68718952447,47448061,15990781,67108351,379518967,440239,1760959,23724031,81919,31981567,115831,20983,167770111,110059,2826463,370687,65521,167863,42967423,369300078463,388627423231,1073733343,1766539,231661,88327,13759,14479,20479,78079]
  let chunks : List (List (ℕ×List ℕ)) := ([[[6662488,24,9,2,6],[16594764,6,25,18],[23132115,25,18,13],[33554432,18,28,13,43,11],[39274557,28,36,13,11],[53620102,36,13,11,7],[70507627,13,11,7],[100751810,11,7],[128260611,7],[134217728],[118768871],[82959265,7],[94800717],[78881788],[69481891,11,7],[81542888,7]],
    [[92955638],[77600145],[60529141,7],[66598724],[58329252],[47630576,13,11,7],[59746313,11,7],[68452452,7],[76318313],[65652256],[53004948,7],[57602035],[51310333],[47160260,11],[52423157,7],[56915604]],
    [[42857714],[36253637,13,43,11],[42870696,43,11],[47410155,11],[52732121,7],[57279975],[47176036,52],[43877708],[39447716,11],[43063992],[39285498],[33554432,43,11],[35836409,11],[38796038],[35702482],[33554432,11]],
    [[33554432],[33554432],[29157729,36,13],[33524012,13],[33554432,11],[35419811],[33290343],[25659146],[21442725,18,28,13],[26523688,28,36,13],[32372839,36,13],[33554432,13],[37098304],[33554432],[30088501,13],[33554432]],
    [[29900135],[25110606,13],[28116482],[23596937],[19483206,36,13],[21340438,13],[23473125],[21245509],[13716205,2,6,18],[104423703,18,43,52,7,37],[536870912,7,37,46,26,29],[1577896482,46,29,38],[3535556603,29,38,8,1,0],[36969664769,0,3,4],[288909066277,34],[412904715647,53,54]],
    [[448742361756,54],[489080508920],[446813705322],[72756728955,4,34],[139151070064,34],[167398609219],[78709152643],[46850642275],[8822829094,8,1,0,3,4],[12487401219,1,0,3,4],[24410013693,0,3,4,21],[42740668916,3,21],[85068407207,21,34],[125970776539,34],[137438953472],[92202067918]],
    [[51072461793],[34100457761,4,21],[34359738368,21],[39879287554],[34359738368],[26270707422,21],[29670911296],[26917974584],[18075515731,3,21],[23798935922,21],[26555827478],[19622737614],[14975453094,4],[14772731855],[12017133667],[14271298719,0,3,4]],
    [[20657696730,3,21],[27198722312,21],[30349440422],[22425943967],[17114779146,4,21],[17234825564,21],[18635894278],[18310947990],[14019970573],[11288583736,3],[13283687582],[9996245556,4],[9389891341],[8589934592],[4006742850,1,0],[5283233055,0]],
    [[5966037491,3],[6411334592],[4447962812],[4579132940,0],[5083383919],[3874712876],[2328750346,38,32,8,1],[4145822069,32,8,1,0],[8589934592,33,8,1,0,4],[19789336378,8,1,0,4],[45562131864,4,30],[64964257971,30],[77830204984,34],[85941564548],[50589449202],[52070782076,4,30]],
    [[75791087656,30,34],[90801121210,34],[100264201972],[82272477575],[57816235035],[34359738368,30],[35371528383],[20516469378],[11485628751,1,0,4],[21241195751,0,4],[34359738368],[22197646153],[16049286077],[10945322011],[13126418511,0,4],[18342013218]],
    [[12769526829],[10463569270],[8589934592],[4808962293,1,0],[6542442876,0],[7622793367],[5458878444],[5495954392,0],[6238714981],[4620016829],[3450351925,33,8,1,0],[4544817589,8,1,0],[5354201374,1,0],[7444950101,0],[8589934592],[6172383823]],
    [[6119084166,0],[7054148797],[5121020586],[3897664594,1,0],[5117980309,0],[5756158472],[4313940367],[4454472170,0],[4930215538],[3772613270],[2524275690,1],[3149306179,0],[3379889548],[2884885810],[2147483648,8,1],[2147483648,1]],
    [[2518070507],[2346132527],[930194731,46,26,29,31],[1540141347,26,29,31],[2875933896,29,31,8,1],[11462100501,8,1,0,3,4],[18524546451,1,0,3,4],[44997371280,0,3,4],[549755813888,53],[598566563876],[94501469172,4],[221783295083],[60080533502],[34217079798,3],[48548870893],[24583519794,4]],
    [[26849755366],[18951410972],[21170872909,0,3,4],[34359738368,3],[55484167540],[28095385466,4],[31324621217],[22109932947],[16003383384,3],[20332635512],[13524612238,4],[13149329419],[10920399918],[4658398716,8,1,0],[5512544746,1,0,3],[7714558863,0,3]],
    [[8589934592,3],[8873770366],[8475771104,4],[8159551237],[6383773339,3],[6976303137],[5948852273],[6300047833,0,3],[7295736526,3],[7972912578],[6798684464],[5265685940],[3180140431,1,0],[4064359099,0],[4456751986],[3451915074]],
    [[3634445107,0],[3945044503],[2247439609,32,31,8,1],[3274807859,31,33,8,1,0],[5803347956,33,8,1,0,3],[8589934592,8,1,0,3,4],[11367816377,1,0,3,4],[20890845753,0,3,4,16],[34359738368,3,16,30],[53601174384,16,30],[74019296809,30],[86195435576],[59709122812],[39758799414,30],[43023304840],[35224248649]],
    [[27604344422,4,16],[30630340721,16],[34359738368,30],[34359738368],[32175172235],[21761772840,16],[24955932034],[23407396404],[15820185401,3,16],[20037825938,16],[22714826861],[17443215631],[13393537969,4,16],[13004966077,16],[14279197479],[14538821479]],
    [[10820644665],[12991776091,0,3,4,16],[18080184668,3,16],[22900328833,16],[25959746013],[19935070487],[15306881027,4,16],[15172438516,16],[16659037316],[16615772987],[12624070276,16],[13636565282],[13922641084],[10365701959,3],[12023966744],[9265737823,4]],
    [[8643122927],[8589934592],[7191517428,1,0,3],[9179516716,0,3,4],[11457956616,3],[13221580606,16],[14186891405],[10277859612,4],[9761617112],[8639546680],[8589934592,3],[8589934592],[7952416489],[8218871436,0,3,4],[8592577824,3],[9547648091]],
    [[8589934592,4],[8547442977],[8159551237],[6777038880,3],[7448662002],[6288930178],[4245081250,8,1,0],[4943028243,1,0],[6760723502,0,3],[7920756753,3],[8589934592],[7338292163],[5632283582,3],[6088535552],[5649172477,0,3],[6436892072,3]],
    [[6958322314],[6046848463],[4743619374],[3675121994,1,0],[4785066668,0],[5338432494],[4042975969],[4200137953,0],[4620542187],[3563738924],[3206118016,8,1,0],[3588833621,1,0],[4657488880,0],[5180129326],[3938794220],[4101522738,0]],
    [[4501477421],[3482543852],[2429017070,1],[3020014978,0],[3231418851],[2776018867],[1937068684],[1431378202,29,31],[2147483648,32,31,8,1],[2819301789,31,33,8,1],[4511604177,33,8,1,0],[6585187043,8,1,0],[8432104228,1,0,4],[10984528008,0,4],[14414510325],[10494450064]],
    [[8885199970],[8159551237],[8589934592,0,4],[10154505665],[8589934592],[7867899995],[5308164575,1,0],[7367211093,0],[8589934592],[6111282402],[6066470735,0],[6984318683],[5078890590],[3509965633,8,1,0],[3973907976,1,0],[5233343101,0]],
    [[5902496230],[4407534745],[4541607398,0],[5037180453],[3843998001],[3111037916,1,0],[3965849488,0],[4338579511],[3370647793],[3555470851,0],[3852167671],[2768242716,8,1],[3048981416,1,0],[3877813866,0],[4233437574],[3297923232]],
    [[3484549178,0],[3769053939],[2169077491,1],[2671700378],[2478945192],[1768095596],[1256494480,32,31],[1523749929,31,33],[1911210631,33],[2147483648,8,1],[2147483648,1],[2475060486],[2308751970],[1705085101],[1508709970],[1061574938]],
    [[583543658,26,29],[747802488,29],[945114550,32],[1088751243,33],[1178288234],[697112284,32],[772260532],[567213636,29],[673933711,32],[743916928],[537564525,32],[581174891],[134217728,7,37],[142152677,37],[167495403],[134217728]],
    [[108307421,7,37],[133754784,37],[134217728],[125137577],[123904921,37],[134217728],[117481299],[17896632,18,13],[21302559,36,13],[23542785,13],[26165424],[23427305],[19372729],[15631656],[9887972,6,18],[11890190,18]],
    [[13303316],[10846074],[7515177],[4833313,9,6],[8558333,6,25,18],[10311743,25,18],[12333189,18,28],[14152407,28],[15945921],[13673413],[11553461],[9905855,18],[11046340,28],[12109421],[9396508],[5346763,25]],
    [[5843366],[4511584,6],[4955812],[2550369,5,24],[5003838,24,2,6],[9089876,2,6,25],[23870481,6,25,41],[33724110,25,41,11],[62389768,28,41,11,7],[108504416,41,11,7,12],[135083682,11,7,35,12],[189607083,7,35,12],[265364667,35,12],[441892517,12,38],[691739682,22,38],[1127050015,38,55]],
    [[1430484400,55],[1580926861],[1218400028],[795277734],[481977519],[377119083,22],[477709169,38],[524902508],[265346367,12,26],[377082125,22,26],[477649868,26],[536870912],[439458859],[294790223],[240537977,22,26],[277855792,26]],
    [[310311058],[264485100],[169573343,35,12],[227699777,12],[305340628,22],[368097373],[209185923,22],[236850199],[169565871,12],[209174551,22,26],[236835620,26],[260015708],[227051870],[159081103,22],[174588830],[134217728,7,12]],
    [[147509812,12],[176600655,22],[195919595],[139505844,22],[151290507],[129692445,12],[134217728,22],[138257345],[123464444],[76819911,11,7,35,12],[91838291,7,35,12],[106575279,35,12],[126941676,12],[134217728,22],[135135629],[120972784]],
    [[106572327,12],[120968981],[102333328],[86867441,35,12],[99936165,12],[112490106],[96199391],[86865480,12],[96196986],[84028377],[71944956,7,12],[80685180,12],[88675021],[78230132],[68858175,12],[74594094]],
    [[37535332,11],[40794994],[36332427],[33554432,28,41],[38100688,41],[43037715],[33554432],[25718884],[10754715,25],[12601066,28],[13784299],[10374693],[7591466,6],[8388608],[5469963],[3774411]],
    [[2917270,24,2],[4277280,2,6],[6035961,6,25],[6727497,25],[7406333],[6576801],[4613324],[3640780],[2316397],[946503,17,5,24,9],[1167672,5,24,9],[1802695,24,9,2],[2097152,9,2],[2471761,2],[3076006],[2285710]],
    [[2097152,2],[2211142],[2097152],[1420828,9],[1757684],[1385963],[1386025,24,9,2],[1682568,9,2],[2075009,2],[2097152],[1942288],[1641810,2],[1888179],[1557597],[1106280,9],[1300313]],
    [[1085028],[887963,5,24],[1282820,24,2],[1532863,2],[1745502],[1428450],[1027133],[1056753,24,2],[1220797,2],[1351965],[1153639],[852007],[565431,47,10,39,5],[1185184,5],[2097152,2],[2443223]],
    [[1533960,39,5,23],[1883423,5],[2929871,2,48],[4065961,48],[4749140,6],[5355544],[3268700],[2110963,2,23,40,56],[2536497,23,40,56],[3024198,48],[3320241],[2402079],[2401044],[2438197],[2097152],[2097152]],
    [[1737277],[524288,5],[802435],[816917],[681237,47,10,39,17,5],[1430308,17,5],[2097152,5],[3626364,2,19],[5543523,19],[6818062],[4131602],[2101398,2],[2628079],[1702182,39,17,5,23],[2092802,17,5],[2597394,5]],
    [[6177086,2,19,6],[9544961,19,6],[13043571,6],[17606330],[11778707],[7474544,6],[8388608],[7041249],[3042737,2,19],[4013188,19],[4523306,6],[4969960],[3327230],[2097152,5,23,40],[3322138,2,23,40,19],[4293850,23,40,19,6]],
    [[5605521,19,6],[6480511,6],[7284446],[6197110],[4456650,19,6],[5094696,6],[5668478],[4889607],[4789169,6],[5214458],[4632606],[4056543,19],[4495825,6],[4868584],[3291024,19],[3626400]],
    [[3611096],[2239406],[2097152],[2252503,2,23,40],[2660772,23,40],[3112016,19],[3364190],[2556586],[2567692],[2124858],[1908751],[644761,17,5],[768747,5],[1176581,2],[1325289],[952349]],
    [[788766,5],[1114135,2],[1222368],[939567],[524288,10,49,17,5],[1142259,49,17,5],[1651012,17,5,9],[2097152,5,9],[3725235,9,2],[6408798,2,6],[10109770,6],[12650886],[7343915],[5291945,6],[5913728],[2645659]],
    [[2297782,9,2],[3097909,2],[4109724],[2811126],[2097152],[1480730,5],[2097152,2],[2416779],[1752533,2],[2036122],[584526,17,5],[684629,5],[1022724,9],[1186386,2],[1337741],[848971,9]],
    [[958762],[556218,5],[801571],[690768],[672624,49,39,17,5],[792452,39,17,5,9],[776917,17,5,9],[919943,5,9],[1338854,9,2],[1576035,2],[1801703],[1498274],[1050267],[1094487,9,2],[1248024,2],[1385438]],
    [[1198757],[867864],[913122,5,9],[1246175,9,2],[1416211,2,23],[1567423,23],[1713813],[1534651],[1361775,23],[1470934],[1017563],[1057759,9,2],[1177788,2],[1280526],[1139893],[869941]],
    [[642299,17,5],[737032,5],[1029109],[878366],[757604,5],[1004876],[878667],[524288,39,17,5],[493545],[524288,5],[636139],[575127],[440239],[74339,20,14],[124124,14,44],[161293,44,10]],
    [[195284,10],[299971,57],[344591],[238267],[131072,10],[153010],[105825,27],[123446,44],[131072,10],[152185],[78217,20,14,50],[118084,14,58,27],[143199,27,10],[169371,10],[233405],[192915]],
    [[109046],[131072,10],[143830],[104351,50,27],[99295],[117592],[71056],[74898,14],[98527,42,27],[111996,27],[127392],[110248,47],[110059],[69128,50],[65521],[53847,59,60,61,45,20,14,15]],
    [[70773,20,14,15],[114493,14,15],[145399,15,10],[239266,10],[387504],[211008],[131072,10],[172936],[98743,15,27],[131072,27,10],[131072,10],[171883],[144991],[113915],[87478],[68581,45,14,15]],
    [[86963,15],[126557,44],[131072,10],[165587],[94527,15],[126890,44],[131072,10],[156371],[84153],[73054,45,20,14,15],[89658,20,15],[131072,15,10],[192097,10,51],[293976,51],[356390],[224162]],
    [[179851,51],[201432],[118268,27],[131072,10],[150627],[106700,14,15],[131072,15,10],[174571,10],[241673],[168447],[131072,10],[146928],[95360,15,27],[120076,27],[131072,10],[146294]],
    [[106298],[86731],[57947,20,15],[84305,15,42],[109128,42],[130930],[96751],[68686],[70151,14,15],[90472,15,42],[112428,42],[130312],[101704],[82669,62,42],[78079],[91948]],
    [[65064,15],[75695],[60928],[32768,20,14],[32985,14],[38001],[32768],[32768,45,20,14],[32768,20],[32768],[32768,14],[37360],[32768],[32768,45,20,14],[32768,20],[36575]],
    [[37540,14],[42668],[36032],[32768,20],[32768],[32768,14],[35311],[32768]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_3 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<55 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_1 : ¬∃z∈([(5503,{3,11,31,43,61,5503}),(5791,{3,11,31,43,61,5791}),(13759,{3,11,31,43,61,13759}),(14479,{3,11,31,43,61,14479}),(20479,{3,11,31,43,61,20479}),(20983,{3,11,31,43,61,20983}),(23167,{3,11,31,43,61,23167}),(31231,{3,11,31,43,61,31231}),(79,{3,11,31,43,79}),(127,{3,11,31,43,127}),(619,{3,11,31,43,619}),(61,{3,11,31,61}),(79,{3,11,31,79}),(109,{3,11,31,109}),(127,{3,11,31,127}),(43,{3,11,43}),(79,{3,11,79}),(109,{3,11,109}),(127,{3,11,127}),(19,{3,19}),(23,{3,23}),(29,{3,29}),(31,{3,31}),(47,{3,47}),(59,{3,59})]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[47439871,2885156863,2147483647,16777183,189759487,524287,31981567,63963007,7995391,1048573,379518967,12144607231,4194271,15990781,11861887,741373,2498527,2965471,79952863,42967423,1760959,127926013,67108351,536866807,1518321151,7590275281,6073286143,370687,379510783,255852511,511705021,23724031,20467810303,369300078463,655351,42949083103,499711,1310719,1023410041,33554167,5242807,16374560767,85898166271,12146703871,1342158847,10485613,189791743,92671,131071,440239,4997119,10485751,2826463,2046816223,388627423231,32749121311,88327,883279,9994219,2147477503,47448061,3533119,156157,56528833,388694523871,8159551237,261992970751,5791,14479,20479,23167,31231,46327,78079,81919,110059,29654959,312313,22611703,130996485247,22527301844503,97172578303,180864511,167770111]
  let chunks : List (List (ℕ×List ℕ)) := ([[[56600,67,68,69,70,71],[472179,72,73,74,56,47,75,48,27,49],[2097152,27,49,36,5,57,37,20],[4425277,49,36,5,15,37,20],[31192015,8],[40310578,13],[58856833],[18982101,20,58],[187095574,7],[294932416,21,46],[414339461,46,28],[536870912,28],[536870912],[479821447],[366033463],[18746152]],
    [[19335619,20,50,8,3],[83472940,8,3,6],[637673291,46,29,28],[960330791,29,28],[1537379033,28,30],[2147483648,30,2],[3374852384,38,2],[5035330116,2],[7893148746],[4804937024],[2695610226],[2147483648,38,2],[2164062630,2],[2887894073],[2338086299],[1285659806]],
    [[849364385,28,30],[1094266859,30],[1391926427,38],[1611042131],[1018406786],[766457346],[134217728,6],[218864653,46],[247393676],[112954412],[23781156,3],[27708794],[24215799,13,3],[27713100,3],[32136821,76],[29654959]],
    [[27526756],[21389935],[8480909,37,20,50,8],[24028110,8,51],[33554432,51,13],[38052489,13],[49935366],[33826481],[31170931],[13088005,8],[16454991,13],[18884018],[8388608],[9487244],[6680893],[4728486]],
    [[2978468,36,5],[8394444],[9552782,9,8],[62424238,8,31,6],[192730422,31],[718104771,29,28],[998298621,28,30],[1354633308,30],[1842360065,38],[2147483648,59,2],[2147483648,2],[2627482619],[2384371966],[1240265177,38],[1411299854],[885694615]],
    [[84715010,6,60],[115240798,60],[134217728],[103127700],[77563768],[10849006],[3382629,5,37,20],[9110568,9,37,20],[33014637,58,31],[33554432,31],[34683542],[33554432],[21652365,51,3],[26152652,3,31],[30057129,31],[33554432]],
    [[28798171],[24261675,31],[26521923],[13346155],[4559254],[3349511],[3934317,57,9,37,20,61],[4171140,9],[8296480],[5724075,37,20,61,50],[8388608,8],[8388608],[6542206],[4411669],[5273446],[5246715]],
    [[4028663],[3533119],[2097152],[2384077],[2097152],[631785,47,48,62,27,5],[2716816,5,16],[8388608,9,16,17],[28423781,16,17,14],[282474867,0,18,4],[540160497,18,10],[1665099600,10],[2263226746,59,2],[2529847386,2],[3441209198,1],[3820993197]],
    [[3035815840,1],[3327595692],[629798207],[436795472,4],[536870912],[331878038],[122460764,0],[134217728],[33554432],[11046564,17],[17604257,3],[19668017],[10327590],[3144175,17],[3624545],[1986840,62,27,5]],
    [[184319710,31,0,63,22],[613754578,22,4],[4098998319,23,2,1],[11920435796,2,1],[32151393017,1,11,43,32],[130270202571,11,43,32],[458960141690,33],[511983916622],[458710788672,33,64],[511673639278,64],[549755813888],[508742748916],[201241221420],[34359738368,43,32],[43787645826,32],[53287696303]],
    [[39021908450],[34359738368,32],[39020105026],[34359738368],[20313069112,11,43],[24393050558,43,32],[30522611389,32],[34359738368],[27693495644],[24392204892,32],[27692405659],[6079153212,1],[7373917408],[4777787916],[907166991],[301438683,63,22]],
    [[516657177,22,10],[1675802585,10,23],[2510469068,23,2],[6042313937,2,1],[8926425322,1],[12925446446],[8185026783],[3675127292,1],[4211603453],[2147483648,2],[2862664350],[536870912],[536870912,10,23],[536870912,23],[556596221],[536870912]],
    [[218797612,22,4],[369306980,4],[488032029],[255642986],[254114865,4],[293406103],[2934002,5,15,16],[7994862,15,9,16,12],[28548507,16,12,3],[134217728,3,0,22,18],[270783980,0,22,18,4],[516429944,22,18,10],[957997450,18,10,23],[9033203841,2,1,65],[16226784806,1,65],[27122876829]],
    [[16211499979],[12222066116],[8589934592],[1213197778,23],[1494664875],[1125337251],[804287661,10],[976791394],[536870912],[407962159,18,4],[568772268,4,23],[758138315,23],[859254972],[623849269],[497004222],[377258856,4]],
    [[452172070],[307330296],[144855436,22,18],[176626597,18],[216479235],[170614876],[134802300,18],[156838382],[134217728],[48198185,3,39,0],[63368923,39,0],[75204596,0],[86651733],[71306350],[54752150,0],[60578476]],
    [[52656356],[33265650],[14714747,16,12],[28896676,12],[49198983,39,0],[56047286,0],[62167916],[53853156],[20794056],[8765848,12],[10614502],[8388608],[4855626,16,12],[6026889,12],[7038236],[5491349]],
    [[3324382],[2858059,9,16],[3698023,16],[4218309,12],[4604191],[3159210],[1278210,77,27,5],[2097152,27,5],[5586451,15],[22765472],[4499689,9],[7882089],[2097152,5,15],[3667576,15,9],[7258217,9],[14444747]],
    [[5640413],[2435239],[2097152,9],[2236832],[802822,5,15],[1241080,15,9],[1490612,9],[1737626],[1407693],[928505],[929784],[753984,56,47,48,27,36,5,34],[2654035,5,34],[8388608,9,52],[23726307,52],[74222895,78,0]],
    [[110491825,0],[134217728],[87989439],[9790957],[5374970,52,40],[7051059,40],[8388608],[6165024],[2820893,36,5,34],[6477428,34,17],[33554432,17,40,14],[305347228,0,7,4],[630467816,7,10],[7843511397,44,24,53,2,1],[12629366330,24,53,2,1],[50335538325,35]],
    [[57017935926],[32976993157,1],[259776465067,35],[549755813888,33,54],[602549342919,54],[713114546424],[597699420375],[34359738368,1],[195449307076,35],[314848158829],[22461625283],[11386260515,53,2,1],[25661566779,2,1],[1203154514851,54],[1621485178155],[92106616953,42]],
    [[103169213048],[29084550714,1],[91274053740,42],[100141449094],[18809371955],[9539162960,2,1],[20595600014,1],[39796938234],[14250933804],[11202260501,1],[16560615176],[8589934592],[756068006],[536870912,21,4],[741317431,4],[1216593963]],
    [[623570168],[363904030],[61552554,45,14,0],[134217728,14,0,7],[2147483648,2],[2773121833],[159290140,7],[212113873,21],[254275193],[146576408,21],[165544318],[127944021,0,7],[135421215,7],[171792859,21],[198441761],[134217728,21]],
    [[139915062],[70729621,7],[79523214],[37189005],[8287694],[7327676,34,9,17],[31583163,17,40,8,14,3],[109299563,8,3,6,19,0],[2115388033,4,29,44,24],[8272283477,44,24,2,1],[12403184712,24,2,1],[34359738368,1,41],[271959716268,35],[549755813888,33],[549755813888],[38303836894]],
    [[27897773339,1,41],[63430451490,41,35],[87695210515,35],[102669062623],[70910923680],[31763186400],[19327037468,41],[21435403692],[11385852190,2,1],[23798261387,1,41],[45578809596,41],[56889769325],[26554987617],[16965016494,41],[18568159396],[11227840940,1]],
    [[15550391927],[8785029412],[4267494808,30,44,24,2,1],[10717751911,38,44,24,2,1,25],[57693431019,25,11,55],[131150253780,55,79],[161071688498],[137438953472],[95499676173,55,42],[126156824000,42],[137438953472],[105250985450],[67620575206],[32036778884,1,11],[128408846039,11,35],[436659985588,35,66,33]],
    [[1447408672506,66,33],[2199023255552,33],[4302403419582],[2149438460255],[507089958489,33],[549755813888],[484388336298],[138665761969],[34359738368],[26029488196,2,1,25,11],[181326407643,11,42],[46142281768866,80],[46328687796438],[213521593024],[66704610905,25,11],[154988331656]],
    [[123005598677,42],[137438953472],[30370391082],[31689483483],[21407497165,1,25,11],[37547755030,25,11],[49769611733],[48189878634],[22978426518],[24491134449],[15523206191,25,11],[15593601997],[17373801999],[10122581867],[5805835669,24,2,1],[8521131185,2,1]],
    [[11622723875,1],[16318246590,11],[18050675581],[9066206421],[8589934592,1],[9231433679],[6975591124],[5572758808,2,1],[8295456987,1,25],[8733604812,25],[8589934592],[7712462885],[6641832051],[5966859403,1],[7001080548],[4867457891]],
    [[2147483648,24,2],[2257011325,2],[2885940874,1],[3108001292],[2540961006],[2147483648,2],[2501709861],[179240766,6,19,0],[336313023,0,4],[638546457,10],[742676891],[394591259],[228960742,0,4],[442550433,10],[500967361],[260377467]],
    [[261610375],[134217728,0],[161710924],[115584804,0],[134217728],[134217728],[46826160,8,45,14,3,6,19],[91466927,45,14,13,3,0],[228180240,0,4],[380823142,29,10],[434748139,10],[480629165],[415573252],[253591616],[188515764,13,3,0],[2147483648,4,2]],
    [[8889423733,2,1,26],[15832492447,1,26],[26038959947,26],[34359738368],[19455199318],[11960325563,26],[14308511410],[10124332969],[2376041996],[1456072933,4,29],[2985628241,29,2,1],[32198577794,1,26],[131048314275,81],[137438953472],[43873218182],[3939674245,1]],
    [[4365461883],[3267392825],[2230242203,30,2],[3502288982,38,2,1],[4899548689,2,1],[7058074234,1,26],[8552531239,26],[8589934592],[7697008868],[5707209945],[4728660447,1],[5355637812],[3896446706],[2848469418],[281849996,29],[310339447]],
    [[140477819,3,0],[464792392,0,4],[1343842925,10],[1906365483],[536870912],[186499246],[135817267,0],[178373164],[108976338],[74581297,14,3,6,19,0],[134217728,3,6,19,0],[355516801,6,19,0,82,4],[1797316658,4],[4888921717,2,1],[7039181190,1,26],[8524806161,26]],
    [[8589934592],[7674545842],[5692795769],[681608204,4],[1063676326],[711519447,10],[843265055],[354299874],[421291359],[193266504,0,4],[292603615],[211191013],[142683897,0],[204057986],[166023041],[118467636,6,19,0]],
    [[138265919,0],[182620694],[128172195,0],[135676865],[134217728],[92570995,0],[110547196],[72661322,0],[85803409],[85825287],[69782293,3,6,19,0],[106800869,6,19,0],[134217728,0],[156300641],[112252103,0],[134217728]],
    [[131464606],[85290644,0],[100320968],[67254041,0],[78363375],[79531253],[61018319,6,19,0],[72553917,0],[83151483],[57673851,0],[65655791],[68343771],[53333571,0],[58846698],[42967423],[37274899,14,13,3]],
    [[50498920,13,3,0],[68535079,3,0],[103906848,0],[127106873],[77915247],[67406609,0],[76460017],[55414574],[46261238,3],[60062564,0],[67147008],[45744311],[33554432,3,6],[39591399,6],[44145543],[36206426]],
    [[33554432,6],[33695396],[12602774,17,8,14],[19513564,8],[24495553,13],[28080107],[14508536,14],[16155182,13],[17640322],[13826992],[8388608,8],[8388608],[4952754,17],[5945784,40],[6706338],[2097152,27,36,5,34]],
    [[2993514,36,5,34,15],[5977545,5,34,15,12],[33554432,12,3],[71059333,3,39,0,7],[101882130,39,0,7],[130098057,0,7],[135533324,7],[159705060,21],[175340655,83],[189486125],[134217728,21],[138718395],[120342757,7],[134217728,21],[134217728],[114961728]],
    [[83724097,0,7],[95800789,7],[107277600],[92359336],[79572971,7],[87333464],[77184138],[37250477],[16003513,12,40],[23464311,40],[33554432,45,39],[41044733,39],[45703598],[33554432],[21463146,45],[25877175]],
    [[12946572,12],[17430058],[6783138]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_2 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<41 at hi
    interval_cases i <;> decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem section36_0 : ¬∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 := by
  intro possible
  let primes : Array ℕ := #[47439871,2147483647,189759487,379518967,16777183,4194271,189791743,33554167,47448061,2620927,63963007,112699903,1048573,2147477503,7995391,23724031,536866807,127926013,524287,31981567,255852511,1249033,2498071,4996141,31878823,624517,741373,15990781,237153031,3036667903,1518338047,8159551237,511705021,16374560767,67108351,499711,2885156863,2965471,11861887,39969151,1073733343,9992263,127,370687,7590207487,243075901,121518343,79,23167,31231,6073351807,92671,1023410041,32749121311,180864511,1279009663,19,31,43,109,151,61,5503,5791,20983,42967423,97173628927,335743,2826463,121537951,12144607231,255850591,859334617,65521,3,11,23,29,47,59,607,1447,619,5119,13759,14479,20479,88327,131071,723574783,30355576513]
  let chunks : List (List (ℕ×List ℕ)) := ([[[18,74],[60,75,56,76,77,57,78,79],[128,56,57,58,47,59,42],[512,42,60],[928,60,80],[2048,81],[2181],[1096],[666],[297,58,61,47,59,42],[659,61,47,42,82],[32768,83,62,63,84,85,86,64,48,49],[61331,62,63,64,48,49],[2578549,43,35,18,25,22],[8388608,26,22,9,14],[59919922,14,15,19,39,65]],
    [[170703342,27,15],[7789252354,30,1,36,44],[11272179575,1,36,31],[28471197116,36,31],[85494075674],[33453450195],[18500077651],[10463204532],[11110149785,36,44,31],[16360100116,44],[16618386381],[10544688578,31],[9687704900],[10443453151],[8589934592,44],[8589934592]],
    [[7590207487],[536870912,8,20],[11699234757,1,36,50,31],[30840759744,36,50,31,33],[111134278101,33,66],[189639217457,66],[226469819780],[122841786823],[41389962372,31,33],[59748004434,33],[94074026598],[52434941969],[34359738368,33],[36906770965],[34359738368],[19679028928,50,33]],
    [[29111960321,33],[34359738368],[22367120662],[14490589798,31],[14095742056],[10925961576],[598363147,32],[677598210],[80167999,19,39,65,8],[106986152,8],[134217728],[80225630,8],[101725416],[78845228,8],[99516190],[96467016]],
    [[73734680],[56389610],[55704117],[8388608,23],[9431530],[9370863,14],[10614973],[8388608],[5327661,18,9],[39354305,4,15],[48916219,15],[59064985,8],[65901340,10],[72090975],[45667172],[6686941]],
    [[6088896,25,12,22,9],[15679254],[9336015,22,9,14],[11298973,23],[14601061],[13277264,14],[15409733],[10342394],[6367432,23],[7297473],[7550702],[3513527,21],[5418968],[2498071],[844525,87,51,88,67,43,35,18,25],[5023983,18,9,68]],
    [[269891424,0,11,69,2,28],[536870912,11,69,3],[708563344,3],[924263858,89],[1099881652],[670258648,45,3],[1022789085,3],[1542366374],[860143245],[570494296],[283901223,2],[349207946],[277545966,2,28,45],[339641818,45],[411516617],[243829412,45]],
    [[292776810],[323754085],[314642438],[243640597],[6607104,68],[8388608],[6459097],[4710181,35,18,25,22,9,37],[25632681,9,37,38],[132208883,38,24,0,10],[813734155,2],[1424664380],[134217728,0,10],[200232330,10],[328953435,17],[484774062,3]],
    [[536870912],[176215853,17],[212868723,2],[247585887],[140208457,10],[179570812,17],[208893345],[134217728,17],[145031298],[83355771,0,10],[101124113,10],[120113848,11],[112699903],[95846344],[32698615],[24796914,22,9,37,14,38,4]],
    [[66366858,38,4,24,0],[134217728,4,0],[424934297,0,2],[1504961926,3],[2147483648,1],[2613326600],[536870912],[161138294],[109802198,24,0],[133994210,0],[144434148],[134217728],[67052874,0],[81441915],[77161504],[70820654,14,38,4,24,19,0]],
    [[196290584,27,4,24,0,2],[3127839877,1],[4153252354],[2097885258,2,20],[8010921135,1],[10817257182],[4196857783,32,1],[10283079533,52,1],[46999151467,70,90,53],[69371105075,53],[84241554199],[44967894258,53],[52125220323],[53383492911],[19962803446,70],[22618467931]],
    [[5848879819],[335964289,0,2,20],[776596199,20,3],[1115050584,3,32],[1578958523,32],[2147483648,52,1],[2247367702,1],[3012056624],[2418811435],[1425729723,52],[1656499444],[976391786],[408242589,20],[485749618],[386748952],[299591512,20]],
    [[331986597],[214807291],[134217728,4,19,0,46],[283704521,19,0,46,54,2],[788411968,2],[1205952536],[536870912,3],[536870912],[234822277],[271971728],[324081705],[169889187,0],[242155364],[148472637],[121518343],[109252467,24,19,0]],
    [[127439591,19,0],[156337094,0],[233181595],[134856234],[134217728,0],[161607853],[134217728],[72425293,19,0],[93628313,0],[116650745],[85474472],[86846965,0],[102481092],[80882819],[56134597,14,4,19,39,0],[134217728,27,4,0,11]],
    [[279540175,0,11,2,28],[536870912,11,3],[582541652,3],[688172513],[536870912],[293646793,2],[347406912],[318658987],[258324818],[261672158,0,11,2,28,20],[484269412,11,20,3],[536870912,20,3],[617706317,3,32],[737789116,32],[862086975],[702510036]],
    [[572655351],[536870912,3,32],[536870912,32],[586141284],[536870912],[536870912],[270374121,2,20],[315298675,20],[359615758],[302322260],[295646010,20],[327148591],[240140874],[286052042],[142206455,11],[134217728]],
    [[125271304],[77837593,19,39,0],[97641040,0],[117855239,11],[112699903],[77430630,0],[92533866],[90166016],[65752019,0],[74338118],[52979398,0],[59639787],[62275356],[33439305,38,27,4,24],[35127700,27,4],[42999237,4]],
    [[54677187,0],[60486723],[42552288],[33554432,4,24],[39503107,24],[36710074],[33554432],[33554432,24],[33554432],[31878823],[30027959,4],[33554432,19],[33554432],[28280115],[10126000,21,37],[134217728,24,0]],
    [[143277779,0],[288497864],[153356101],[17666636],[4643734,37],[5773934,23],[6748875],[5742123,37],[7120977],[5599587],[2270818,67,43,35,18,25],[4336557,18,9,5],[17995122,9,5,4],[34056241,5,4,15],[105320532,4,15,7,0],[168783626,15,7,0]],
    [[414570891,7,0,8,2],[2738647736,40,1],[3477863069,1],[4690536295],[3575018860],[995253566,3],[1273572442],[994953320,2],[1767034571],[506847433],[290596396,0,2],[536870912,3],[551189193],[333106098],[239915410],[135516118,7,0,8]],
    [[204262985,0,8,2],[318568733,8],[577374007,3],[661199257],[318537965,2],[370344196],[224391479],[177854091,8],[258646550],[177844500],[134217728,0],[150338578],[129228766],[40990108,15],[47884654,0,8],[52282366,8]],
    [[57568530],[52281537],[38683851],[28009440,4,15],[32536000,15],[33554432,7],[33554432],[31065900],[19761458],[5196337,5],[5931156],[4836628],[4639024,35,18,25,26,22,9,5],[14054529,9,5],[25409033,5],[39879326,7]],
    [[44263254],[19499612],[14773831,12,22,9,5,14],[180031956,19,39,0,34,11,46],[301101421,0,34,11,2,6,28],[536870912,34,11,6,3],[951971484,11,6,3,16],[2057189596,6,3,16],[7444142887,16,13,1],[137438953472],[8589934592,1],[14852280842],[9941213458],[2826173194,16,13,1],[5034898368,13,1,29],[6257488548,1,29]],
    [[8589934592,29],[10110733184],[7554800858],[7300398234,29],[8589934592],[5842098100],[3174299466,1,29],[4223609504,29],[4689501326],[3477199223],[3703348072,29],[4056730860],[2391257891,13,1],[2635846771,1],[3425532853,29],[3725735729]],
    [[3075153666,29],[3314935674],[1483461037,3,16],[2058074348,16],[2338183565,13,1],[2535363234,1],[3164413048],[2897557282],[1848250607],[1159765248,16],[1371372725],[1090031675],[578746245,6,3],[775918456,3],[935262074],[662999493]],
    [[575216437,3],[645049809],[536870912],[443112486,11,2,6,28],[528132652,2,6],[554459800,6,16],[732880191,16],[826953464],[606672556],[554436856,16],[606645087],[531816742,6],[554524050,16],[598694417],[531798649,28],[536870912,16]],
    [[536870912],[438308134],[318955194,2,6],[370908296,6],[443064750],[370898028],[339590428,6],[389351791],[339583051,28],[324233700],[283827007],[227511110,0,34,2,6],[378962983,34,6],[572654638,6,3,16],[765008246,3,16],[919456316,16]],
    [[1072526799],[868090342],[655017397,16],[729152406],[628523031],[454606951,3],[505018317],[317096227,2,6],[368396795,6],[439485740],[368386666],[252765421,6],[284320337],[252760653],[246980413,34,11,6],[335061436,11,6]],
    [[364627930,6],[434132559,3],[479876911],[383409866,3],[413228817],[250985458,6],[282070195,71],[258838890],[272290244,71],[255850591],[222707594,11,46,54,2,6],[222265132,54,2,6],[206353311,6],[231526279],[246306701,6],[276174348]],
    [[246302173],[183037924],[209301000,6],[230482177],[243085653,6],[267563973],[243081872,28],[237153031],[174188590],[143812961],[21925308,5,23,4],[33554432,23,4,7],[68262076,4,7,0],[103280613,7,0],[134217728,0],[146216207]],
    [[126171030],[82197122,0],[96068248],[77562593],[37933537,7],[41878939],[34667556],[33554432,4],[33840114],[24604889],[24731609,5,14,4],[35468898,14,4,19,7],[51921088,27,4,7,0],[67598911,4,7,0],[94915789,7,0],[118949898,0]],
    [[134217728],[110742099],[78961600,0],[89616027],[75258858],[66655494,7,0],[77677383,0],[87965488],[74091368],[58372881,0],[63997634],[56324283],[41777670,19,7],[46076999,7],[51088052,0],[55345295]],
    [[45855830],[38520378,7],[41961215],[38365682],[31745661,27,4],[33554432,4],[36276987],[33554432],[27642175],[19740523,14,4],[23967307,27,4],[26840850,4],[30303801],[26690852],[21551846],[17020253,27,4]],
    [[18420727,4],[19988331],[18349954],[8388608,21,5],[22069366,5,41],[35492258,41,7],[55043601,7,0],[65845093,0],[76457106],[62268499],[39690568],[28325454],[9849157],[8388608,22,9,5,14],[9043101,5,23],[11528774,23]],
    [[14987100],[11041660],[10670652,5,14],[13541582,14],[15766915],[12005909],[9465934,14],[10502072],[8689028],[4573641,5],[5133413,23],[5721259],[5441667,5],[6101324],[5110014],[3654875,18,9]],
    [[8515003,12,9,5],[20275740,9,5],[37234906,5,15],[101765741,15,7,0,10],[134217728,7,0,8,10],[169942608,0,8,10],[228379634,8,10],[348035673,10],[536870912,17,3],[667758666,3],[763744238],[536870912],[306564409,17],[369877364],[228366079,10,2],[306539986,17,2]],
    [[369841812,2],[429656183],[346524263],[249842742],[209748145,17,2],[237571215,2],[260902610],[227727858],[153670538,8,10],[199919122,10],[257379993,17],[300575835],[185504275,17],[206938529],[153664401,10],[185495332,17]],
    [[206927400,2],[224406624],[145003680,17],[157778025],[129908333,0,10],[135327428,10],[159419252,17],[174996205],[134217728,17],[138502716],[120180401,10],[134217728,17],[134217728],[114813558],[41936266],[30969345,15]],
    [[33554432,7],[33554432],[11088120,5],[13669310],[9959192],[4135447],[4145581,25,12,22,9],[6757311,12,21,5],[11005147,21,5],[33628982,5,41,15],[101338814,41,15,7,0],[341870303,7,0,2],[1264565558,2,72,40],[2278192282,72,40,55,30,13,1],[2436859092,40,30,13,1],[3152273896,30,13,1]],
    [[3978202139,13,1],[4882727405,1],[7583540257],[5859269074],[3694603278,1],[5354777995],[4433521751],[2902733823,13,1],[3356419207,1],[4773831128],[4027701248],[2748777804,1],[3782721493],[3298532157],[2767524984,55,30,13,1],[3376335376,30,13,1]],
    [[4144312652,13,1],[4938532114,1],[7127545541],[5761617641],[3885398015,1],[5337755254],[4532962395],[3263184513,13,1],[3736307905,1],[5098203321],[4359024081],[3100501518,1],[4111986655],[3617250526],[2675299426,30,13,1],[3135726499,13,1]],
    [[3570151661,1],[4835021370],[4165175287],[2985210813,1],[3939051263],[3482744794],[2603760232,13,1],[2896412229,1],[3807042363],[3379146514],[2499129716,1],[3228774662],[2915650526],[1201095312,40],[1352374037],[1402181201,55]],
    [[1543162222,30],[1685955574],[658882078,3],[770329340],[402263376],[134217728,7,0,8],[189799701,0,8,2],[284729723,8],[536870912,3],[536870912],[284705144,2],[325388071],[207058209],[166787615,8],[235885627],[166779180]],
    [[134217728,0],[142354525],[123285138],[46736680,15],[55916346,0,8],[62006857,8],[69584860,34],[76166281],[62005692],[38133527],[14084864],[9650520,5],[11939871,41],[13260276],[7805213],[5776974,22,9,5]],
    [[5931476,5,23],[6723877,23],[7573222],[6582734],[6856461,5],[7762902],[6407342],[4031199],[4673605,5],[5077752],[2715027,21],[3469108],[902679,43,18],[1297685,18,26],[2097152,26,12],[2511609,12]],
    [[3302690,9],[3778874],[2284836],[1661138],[1437781,12],[1666254],[1093699,35,18,25,26],[1400142,18,26],[2097152,26,12],[2419930,12],[2996147,9],[3311624],[2241318],[1726136],[1658389,25,26,12],[1774717,26,12,21]],
    [[2097152,12,21],[2270115,21],[2774353],[2193887],[2097152,21],[2097152],[2068645],[2038358,12],[2097152],[1910140],[1060720,26],[1291739,21],[1483518],[1282966],[1016279,18],[1512769,12]],
    [[1719494],[1208018,25,12],[1200136,12],[1355250,21],[1520197],[1336310],[781270],[69329,48,73],[110759,51],[130212],[65521],[83413,49],[113809,51],[129742],[76318,73],[69104]]] : List (List (List ℕ))).map (fun ch=>ch.map (fun v=>(v.headD 0,v.tail.map (fun i=>primes[i]!))))
  apply OMA.MultiPrimePrefix.segment_by composite36 (by decide) pr bal off low high possible (section36_1 pr bal off low high) chunks
  · decide +kernel
  · intro i hi
    change i<48 at hi
    interval_cases i <;> decide +kernel
end
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap36 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣163805)
    (bal : C*(∏q∈Q,(q+1))=2^t*163805*(∏q∈Q,q)) (off : ∀q∈Q,q∉({5,7,13,181,8191,16381}:Finset ℕ))
    (low : (10*(163805:ℚ)/1048576)*(2^50/(2^50+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(163805:ℚ)/1048576) : False := by
  exact section36_0 pr bal off low high ⟨(2,∅),by simp,initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)⟩
set_option maxRecDepth 16384 in
theorem core819025 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣819025)
    (flat : (2^a+1)*(∏p∈(819025:ℕ).primeFactors,(1+p^(819025:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*819025*(∏q∈S,q)) : a<50 := by
  rw [show (∏p∈(819025:ℕ).primeFactors,(1+p^(819025:ℕ).factorization p))=851812 by decide +kernel] at flat
  exact original (T:=({7,13,8191,16381}:Finset ℕ)) (F:=({5,7,13,181,8191,16381}:Finset ℕ)) (X:=1048576) (d:=163805) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap36

theorem listed55 {c a : ℕ} {S : Finset ℕ} (mem : c∈([225,1125,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,41503,50625,54675,54925,60025,64827,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025]:List ℕ)) (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q)) : a≤46 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h:=core225 ar ord flat; omega
  · have h:=core1125 ar ord flat; omega
  · have h:=core3025 ar ord flat; omega
  · have h:=core3267 ar ord flat; omega
  · have h:=core5625 ar ord flat; omega
  · have h:=core6075 ar ord flat; omega
  · have h:=core8575 ar ord flat; omega
  · have h:=core9261 ar ord flat; omega
  · have h:=core9801 ar ord flat; omega
  · have h:=core16875 ar ord flat; omega
  · have h:=core27225 ar ord flat; omega
  · have h:=core27783 ar ord flat; omega
  · have h:=core30375 ar ord flat; omega
  · have h:=core30625 ar ord flat; omega
  · have h:=core41503 ar ord flat; omega
  · have h:=core50625 ar ord flat; omega
  · have h:=core54675 ar ord flat; omega
  · have h:=core54925 ar ord flat; omega
  · have h:=core60025 ar ord flat; omega
  · have h:=core64827 ar ord flat; omega
  · have h:=core77175 ar ord flat; omega
  · have h:=core83349 ar ord flat; omega
  · have h:=core91125 ar ord flat; omega
  · have h:=core114075 ar ord flat; omega
  · have h:=core136125 ar ord flat; omega
  · have h:=core151875 ar ord flat; omega
  · have h:=core165375 ar ord flat; omega
  · have h:=core177147 ar ord flat; omega
  · have h:=core180625 ar ord flat; omega
  · have h:=core194481 ar ord flat; omega
  · have h:=core204363 ar ord flat; omega
  · have h:=core214375 ar ord flat; omega
  · have h:=core231525 ar ord flat; omega
  · have h:=core264627 ar ord flat; omega
  · have h:=core273375 ar ord flat; omega
  · have h:=core290521 ar ord flat; omega
  · have h:=core342225 ar ord flat; omega
  · have h:=core453789 ar ord flat; omega
  · have h:=core455625 ar ord flat; omega
  · have h:=core483025 ar ord flat; omega
  · have h:=core496125 ar ord flat; omega
  · have h:=core540225 ar ord flat; omega
  · have h:=core583443 ar ord flat; omega
  · have h:=core600625 ar ord flat; omega
  · have h:=core680625 ar ord flat; omega
  · have h:=core694575 ar ord flat; omega
  · have h:=core750141 ar ord flat; omega
  · have h:=core759375 ar ord flat; omega
  · have h:=core765625 ar ord flat; omega
  · have h:=core819025 ar ord flat; omega
  · have h:=core826875 ar ord flat; omega
  · have h:=core845883 ar ord flat; omega
  · have h:=core884547 ar ord flat; omega
  · have h:=core950625 ar ord flat; omega
  · have h:=core990025 ar ord flat; omega
end OMA.MultiCensus

namespace Erdos1052.AurifeuilleTower




lemma cast_F (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n - 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

lemma cast_G (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n + 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

/-- Norms preserve divisibility in the Gaussian integers. -/
lemma norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

theorem factor_dvd {n m : ℕ} (h : n ∣ m) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) :=
  norm_dvd (dvd_pow_sub_one_of_dvd h)

theorem other_factor_dvd (n k : ℕ) (hk : Odd k) : (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^(n * k)+1).norm.natAbs) := by
  apply norm_dvd
  simpa [pow_mul] using hk.add_dvd_pow_add_pow ((⟨1,1⟩ : GaussianInt) ^ n) (1 : GaussianInt)

theorem factor_pair {n : ℕ} (hn : Odd n) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) = 4 ^ n + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hshape : n = 2 * k + 1 := by omega
  have h4 : (⟨1,1⟩ : GaussianInt) ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
  have h2 : (⟨1,1⟩ : GaussianInt) ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
  have hprod : ((⟨1,1⟩ : GaussianInt) ^ n - 1) * ((⟨1,1⟩ : GaussianInt) ^ n + 1) = (⟨1,1⟩ : GaussianInt) ^ (4 * k) * (⟨1,1⟩ : GaussianInt) ^ 2 - 1 := by
    rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
    ring
  apply Int.ofNat_injective
  change (((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
  rw [hshape, pow_add, pow_mul]
  simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
  ring_nf
  rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
  have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
    change (((-4 : ℤ) : GaussianInt)^k).re = _
    rw [← Int.cast_pow, Zsqrtd.re_intCast]
  have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
    change (((-4 : ℤ) : GaussianInt)^k).im = _
    rw [← Int.cast_pow, Zsqrtd.im_intCast]
  rw [hreal, himag]
  ring

private lemma coordinates_of_odd_power (j : ℕ) :
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = -(2 : ℤ)^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
      show (⟨1,1⟩ : GaussianInt)^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
    simp only [mul_zero, neg_one_mul, zero_add, add_zero]
    rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp

/-- The two coherent Gaussian factors have the two opposite deviations from 2^m+1. -/
theorem opposite_deviations {m j : ℕ} (e : m=2*j+1) :
    ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) = 2^m+1+2^(j+1)) ∨
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) = 2^m+1+2^(j+1)) := by
  let x := (⟨1,1⟩ : GaussianInt)^m
  have hn : x.norm = (2:ℤ)^m := by
    change (Zsqrtd.normMonoidHom ((⟨1,1⟩ : GaussianInt)^m)) = _
    rw [map_pow, show Zsqrtd.normMonoidHom (⟨1,1⟩ : GaussianInt) = 2 by decide]
  have hf : ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) : ℤ) = x.norm + 1 - 2*x.re := by
    rw [cast_F]; change (x-1).norm = _
    simp [Zsqrtd.norm]
    ring
  have hg : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) : ℤ) = x.norm + 1 + 2*x.re := by
    rw [cast_G]; change (x+1).norm = _
    simp [Zsqrtd.norm]
    ring
  have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
    dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
  rw [hn] at hf hg
  push_cast at hf hg
  rcases signs with h | h
  · left; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith
  · right; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith

end Erdos1052.AurifeuilleTower

namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight

namespace OMA.GaussianWeight
open Finset
open Erdos1052.AurifeuilleTower


private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

namespace Erdos1052.GaussianChainObstruction

set_option maxRecDepth 8192 in
/-- Among the final six terms of the lower-conjugate chain, one is composite.
For odd l its penultimate term already has divisor 3. -/
theorem composite_near_top {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ l+1 ∧ l ≤ v+4 ∧ (Odd l → l ≤ v) ∧
      ¬(2^v*(2^l-1)+1).Prime := by
  by_cases small : l < 6
  · have tab : ∀ i : Fin 6, 2 ≤ i.val → ∃ v : Fin 7, 1 ≤ v.val ∧ v.val ≤ i.val+1 ∧
        i.val ≤ v.val+4 ∧ (Odd i.val → i.val ≤ v.val) ∧
        ¬(2^v.val*(2^i.val-1)+1).Prime := by decide
    obtain ⟨v,h⟩ := tab ⟨l,small⟩ hl
    exact ⟨v.val,h⟩
  by_cases twenty : 20 ∣ l
  · exact ⟨l,by omega,by omega,by omega,fun _ => le_rfl,
      multiple_of_five (by omega) ((by decide : 5∣20).trans twenty)⟩
  let k (r : ℕ) := if r%2=1 then 1 else if r=4 then 2 else if r=8 ∨ r=16 then 5 else 0
  let q (r : ℕ) := if r%2=1 then 3 else if r%4=2 then 5 else if r=12 then 41 else 11
  have tab : ∀ r : Fin 20, r.val≠0 → k r.val ≤ 5 ∧ 2 ≤ q r.val ∧ q r.val ≤ 41 ∧
      (r.val%2=1 → k r.val=1) ∧ (2 : ZMod (q r.val))^20=1 ∧
      (2 : ZMod (q r.val))^((r.val+21-k r.val)%20)*((2 : ZMod (q r.val))^r.val-1)+1=0 := by
    decide
  let r := l%20
  obtain ⟨kl,ql,qh,ko,period,zero⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩
    (fun h => twenty (Nat.dvd_of_mod_eq_zero h))
  change k r ≤ 5 at kl
  change 2 ≤ q r at ql
  change q r ≤ 41 at qh
  change r%2=1 → k r=1 at ko
  let v := l+1-k r
  have vm : v%20=(r+21-k r)%20 := by dsimp [v,r] at *; omega
  have reduce (i : ℕ) : (2:ZMod (q r))^i=(2:ZMod (q r))^(i%20) := by
    calc
      _ = (2:ZMod (q r))^(i%20+20*(i/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have dv : q r ∣ 2^v*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,reduce v,reduce l,vm]
    exact zero
  have pos : 2^6 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have lo := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos v)
  refine ⟨v,by simp only [v]; omega,by simp only [v]; omega,by simp only [v]; omega,?_,
    Nat.not_prime_of_dvd_of_lt dv ql (by norm_num at pos; omega)⟩
  intro odd
  have parity := Nat.odd_iff.mp odd
  have kr := ko (by dsimp [r]; omega)
  simp only [v]; omega

end Erdos1052.GaussianChainObstruction

namespace OMA.LocalChainDescent
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)

/-- A prime in the core occurs strictly above each known composite, provided the
lower conjugate and the shifted simple primes in this descending chain are tight. -/
theorem above_composite {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1))
    {v : ℕ} (vpos : 1≤v) (vle : v≤l+1) (comp : ¬(2^v*(2^l-1)+1).Prime) :
    ∃ p∈c.primeFactors, ∃ u, v<u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  change ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 at cap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  have vlt : v<l+1 := lt_of_le_of_ne vle (fun eq => comp (eq ▸ root_pr))
  by_contra missing
  have off (u : ℕ) (hu : v<u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    exact dvd_mul_right ..
  have chain (u : ℕ) (hu : v≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (v<u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift (u+1) (by omega) (by omega) prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ (by omega)) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ (by omega)) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  exact comp (chain v le_rfl vle).1

/-- The near-top obstruction in its local form. -/
theorem local_witness {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1)) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ l≤u+3 ∧ (Odd l → u=l+1) ∧ p=2^u*(2^l-1)+1 := by
  obtain ⟨v,lo,hi,gap,odd,comp⟩ := Erdos1052.GaussianChainObstruction.composite_near_top hl
  obtain ⟨p,hp,u,uv,ul,repr⟩ := above_composite hl hc entry cap shift lo hi comp
  exact ⟨p,hp,u,by omega,ul,by omega,fun o => by have := odd o; omega,repr⟩

theorem entry_of_product {k c z : ℕ} {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (pz : z.Prime) (oz : Odd z) (src : z∣2^k*c*(∏p∈S,p)) : z∣c ∨ z∈S := by
  rcases pz.dvd_mul.mp src with hd | hd
  · rcases pz.dvd_mul.mp hd with ht | ht
    · have hz := pz.dvd_of_dvd_pow ht
      have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
      exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
    · exact Or.inl ht
  · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)

/-- Local descent inside a full flat balance. -/
theorem flat_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (prime : ∀p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by have := Nat.two_pow_pos l; omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have inc : R (l+1)∣(2^(4*l+2)+1)*U := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dv : z∣R (l+1)*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    apply entry_of_product prime pz oz
    rw [←flat]; exact dv.trans (Nat.mul_dvd_mul inc (dvd_refl _))
  obtain ⟨p,hp,u,lo,hi,_,_,repr⟩ := local_witness hl hc entry cap (fun _ _ _ h => shift _ h)
  exact ⟨p,hp,u,lo,hi,repr⟩

/-- A closed simple-prime component with a single tight lower root cannot
balance a power of two after l=1. -/
theorem pure_impossible {l : ℕ} (hl : 2≤l) {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (flat : (2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))=2^(2*l+1)*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) : False := by
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (dv : z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))) : z∣1 ∨ z∈S := by
    apply entry_of_product prime pz oz
    rwa [mul_one,←flat]
  obtain ⟨p,hp,_⟩ := local_witness hl (by decide : 0<1) entry cap (fun _ _ _ h => shift _ h)
  simp at hp

end OMA.LocalChainDescent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower

theorem gaussian_margins {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) :
    31*2^m ≤ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ≤ 33*2^m := by
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hp : 64≤(2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) large
  have mul := Nat.mul_le_mul_left (2^(l+1)) hp
  rw [←split] at mul
  have pos : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
  rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent

namespace OMA.GeneralComponent
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

theorem no_lower {m l H t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤H+2^(l+1)) (lo : H≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

theorem F_pure_impossible {m l : ℕ} (idx : m=2*l+1) (lg : 6≤l) {T : Finset ℕ}
    (tp : ∀q∈T,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) : False := by
  have lower := (OMA.ElevenComponent.gaussian_margins idx lg).1
  have pos_l := Nat.two_pow_pos l
  have zpos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift
end OMA.GeneralComponent

/- Uniform isolation of 5/4 for a forest with no remaining odd exceptional factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem pure_quarter {C t : ℕ} {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    ¬ |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := by
  intro close
  obtain ⟨lower,upper⟩:=abs_le.mp close
  have init : Q.filter (fun q=>q≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q mem
    obtain ⟨h,le⟩:=mem_filter.mp mem
    have low:=(ord q h).1.two_le
    have neq:=(ord q h).2
    omega
  apply OMA.MultiPrimePrefix.fast_table (d:=1) (Wits:=({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) (F:=∅)
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide)
    (fun q h=>⟨(ord q h).1,(ord q h).2,(ord q h).1.not_dvd_one⟩)
    (by simpa using flat) (by simp) (by linarith) (by linarith) init
    [(8,[7]),(32,[13,31]),(210,[103,127]),(512,[]),(655,[]),(118,[61]),(128,[127]),(216,[])] (by decide +kernel)
end OMA.ResidualGaussian

/- Track both odd and binary allocations between the two coprime Gaussian seed factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem split {F G k d : ℕ} (od : Odd d) {P : Finset ℕ}
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : F*G*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    ∃ T⊆P, ∃ i≤k, ∃ e, e∣d ∧ F*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      G*(∏q∈P\T,(q+1))=2^(k-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  obtain ⟨T,sub,i,e,ed,eq,_,_⟩:=OMA.GeneralComponent.component_divisor od.pos ord bal
  let R:=P\T
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(ord q (sub h)).1.pos)
  have rem : 2^i*e*(G*(∏q∈R,(q+1)))=2^k*d*(∏q∈R,q) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←prod_sdiff sub (f:=fun q : ℕ=>q+1),←prod_sdiff sub (f:=fun q : ℕ=>q)] at bal
    calc _ = (2^i*e*(∏q∈T,q))*(G*(∏q∈R,(q+1))) := by ring
         _ = _ := by rw [←eq]; dsimp [R]; linear_combination bal
  have oddR : Odd (∏q∈R,q) := prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
    (fun q h=>(ord q (sdiff_subset h)).1.odd_of_ne_two (ord q (sdiff_subset h)).2.1)
  have oddTotal := od.mul oddR
  have dvd : 2^i∣2^k*(d*(∏q∈R,q)) := by
    rw [←mul_assoc,←rem,mul_assoc]
    exact dvd_mul_right ..
  have cp : (2^i).Coprime (d*(∏q∈R,q)) := (Nat.coprime_two_left.mpr oddTotal).pow_left i
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cp.dvd_of_dvd_mul_right dvd)
  refine ⟨T,sub,i,le,e,ed,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*e from Nat.mul_pos (by positivity) ep)
  calc _ = 2^k*d*(∏q∈R,q) := rem
       _ = (2^i*2^(k-i))*(e*(d/e))*(∏q∈R,q) := by
         rw [←pow_add,show i+(k-i)=k by omega,Nat.mul_div_cancel' ed]
       _ = _ := by dsimp only [R]; ring

end OMA.ResidualGaussian

/- Pure Gaussian components cannot occur in a sufficiently large normalized balance. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


/-- The exact output of a pure component lies between its initial seed and
that seed multiplied by the abundance bound of the full ordinary support. -/
theorem output_bounds {C Y M N : ℕ} (_np : 0<N) {P T : Finset ℕ} (sub : T⊆P)
    (pr : ∀q∈P,q.Prime) (bound : (∏q∈P,(1+1/(q:ℚ)))*N≤M)
    (eq : C*(∏q∈T,(q+1))=Y*(∏q∈T,q)) : C≤Y ∧ N*Y≤M*C := by
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(pr q (sub h)).pos)
  have tpr (q : ℕ) (h : q∈T) := pr q (sub h)
  have lo : ∏q∈T,q≤∏q∈T,(q+1) := prod_le_prod' (fun _ _=>by omega)
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C lo).trans_eq eq) tp,?_⟩
  have mono : (∏q∈T,(1+1/(q:ℚ)))≤∏q∈P,(1+1/(q:ℚ))  := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper := (mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg N)).trans bound
  rw [OMA.LayerBudget.abundance tpr,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast tp)] at upper
  have ni : (∏q∈T,(q+1))*N≤M*(∏q∈T,q) := by exact_mod_cast upper
  apply Nat.le_of_mul_le_mul_right _ tp
  calc N*Y*(∏q∈T,q) = C*((∏q∈T,(q+1))*N) := by linear_combination N*eq.symm
       _ ≤ _ := by simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_left C ni

theorem left_impossible {m l X d t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    (span : 20*d≤2^l) (gap : 5*d<X) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤2^t)
    (hi : X*2^t≤10*d*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) : False := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  change F≤2^t at lo
  change X*2^t≤10*d*F at hi
  have close := (margins idx large).1.1
  change 9999999*2^m≤10000000*F at close
  have top : F≤2^m+2^(l+1)+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> dsimp only [F] <;> omega
  have et : t=m := by
    apply le_antisymm
    · by_contra! gt
      have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at pow
      have low:=Nat.mul_le_mul_left X pow
      have up:=Nat.mul_le_mul_left (10*d) top
      have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
      have diff:=Nat.mul_le_mul_right (2^(l+1)) span
      rw [show 2^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
      have one:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
      have mp:=Nat.two_pow_pos m
      nlinarith only [up,hi,low,delta,diff,one,mp]
    · by_contra! lt
      have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤ m by omega)
      rw [pow_succ] at h
      have z:=Nat.two_pow_pos t
      omega
  subst t
  exact OMA.GeneralComponent.F_pure_impossible idx (by omega) pr eq

theorem right_impossible {m l t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)≤2^t)
    (hi : 2^t≤2*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) : False := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have five:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at five
  rw [one_mul] at five
  have gw : 5*(G/5)=G := Nat.mul_div_cancel' five
  change G/5≤2^t at lo
  change 2^t≤2*(G/5) at hi
  obtain ⟨low,up⟩:=(margins idx large).2
  change 9999999*2^m≤10000000*G at low
  change 10000000*G≤10000001*2^m at up
  have mtpos:=Nat.two_pow_pos m
  have ttpos:=Nat.two_pow_pos t
  have pm : m=t+2 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+1 by omega)
      rw [pow_succ] at h
      omega
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+3≤ m by omega)
      rw [pow_add] at h
      omega
  have gs : 0<G := by have := Nat.two_pow_pos m; omega
  have step : (2:ℕ)^m=4*2^t := by rw [pm,pow_add]; ring
  have norm : 4*G*(∏q∈Q,(q+1))=5*2^m*(∏q∈Q,q) := by
    change (G/5)*(∏q∈Q,(q+1))=_ at eq
    rw [←gw,step]; linear_combination 20*eq
  have gap:=window (k:=4) (b:=5) (fun q h=>(ord q h).1) gs (by decide) (by decide) low up norm
  have small : |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := gap.trans (by norm_num)
  exact pure_quarter ord eq small

end OMA.ResidualGaussian

/- Quantize the Gaussian component's binary output using its fixed odd divisor. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem allocation_index {m l H i e d X : ℕ} (idx : m=2*l+1) (_big : 30≤l)
    (dp : 0<d) (ed : e∣d) (span : 32*d^2≤2^l) (gap : 5*d<X)
    (low : 2^m+1≤H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^i*e) (hi : X*(2^i*e)≤10*d*H) :
    m=i+Nat.log 2 e ∧ X*e≤10*d*2^(Nat.log 2 e) := by
  have ep:=Nat.pos_of_dvd_of_pos ed dp
  have ec:=Nat.le_of_dvd dp ed
  let k:=Nat.log 2 e
  have ph : 2^k≤e := Nat.pow_log_le_self _ ep.ne'
  have up : e<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : 2^(k+1)≤2^l := by
    rw [pow_succ]; nlinarith only [span,ph,ec,dp,Nat.le_mul_self d]
  have kl : k+1≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have lower := OMA.GeneralComponent.no_lower idx kl low lo up
  have eq : m=i+k := by
    apply le_antisymm (by omega)
    by_contra! gt
    have rise:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤ i+k by omega)
    rw [pow_succ,pow_add] at rise
    have shifted:=Nat.mul_le_mul_left (2^i) ph
    have bot:=Nat.mul_le_mul_left X (rise.trans shifted)
    have top:=Nat.mul_le_mul_left (10*d) high
    have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
    have coarse : 20*d≤2^l := by nlinarith only [span,Nat.le_mul_self d]
    have diff:=Nat.mul_le_mul_right (2^(l+1)) coarse
    rw [show (2:ℕ)^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
    have unit:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
    have mp:=Nat.two_pow_pos m
    nlinarith only [top,hi,bot,delta,diff,unit,mp]
  refine ⟨eq,?_⟩
  have split : (2:ℕ)^l*2^(l+1)=2^m := by rw [←pow_add]; congr 1; omega
  have pows : (2:ℕ)^i*2^k=2^m := by rw [←pow_add,←eq]
  have width : 10*d*(2^(l+1)+1)<2^i := by
    by_contra! neg
    have scale := Nat.mul_le_mul_right (2^k) neg
    have expc := Nat.mul_le_mul_left (10*d*(2^(l+1)+1)) (ph.trans ec)
    have strong := Nat.mul_le_mul_right (2^(l+1)) span
    rw [split] at strong
    have ge:=Nat.mul_le_mul_left (d^2) (Nat.one_le_pow (l+1) 2 (by decide))
    have pos := Nat.mul_pos (Nat.pow_pos dp (n:=2)) (Nat.two_pow_pos (l+1))
    nlinarith only [scale,expc,strong,pows,ge,pos]
  change X*e≤10*d*2^k
  by_contra! small
  have discr:=Nat.mul_le_mul_left (2^i) (show 10*d*2^k+1≤X*e by omega)
  have top:=Nat.mul_le_mul_left (10*d) high
  rw [←pows] at top
  nlinarith only [discr,hi,top,width]

end OMA.ResidualGaussian

/- Unless the binary exponent is already bounded, the normalized fixed charge splits into two proper factors. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem abundance_bound {b X d : ℕ} (dp : 0<d) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (flat : (b+1)*X*(∏q∈Q,(q+1))=b*(10*d)*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))*X<10*d ∧ X<10*d := by
  have pz : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(pr q h).pos)
  have h : ((b:ℚ)+1)*X*(∏q∈Q,(q+1):ℕ)=b*(10*d)*(∏q∈Q,q:ℕ) := by exact_mod_cast flat
  have lower : 1≤(∏q∈Q,(1+1/(q:ℚ))) := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  have a : (∏q∈Q,(1+1/(q:ℚ)))*X<10*d := by
    rw [OMA.LayerBudget.abundance pr,div_mul_eq_mul_div,div_lt_iff₀ pz]
    have dp' : (0:ℚ)<d := by exact_mod_cast dp
    by_contra! neg
    have mul:=mul_le_mul_of_nonneg_left neg (show (0:ℚ)≤b+1 by positivity)
    nlinarith only [h,mul,mul_pos dp' pz]
  refine ⟨a,?_⟩
  have := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg X)).trans_lt a
  exact_mod_cast (show (X:ℚ)<10*d by simpa using this)

theorem proper {m l s d : ℕ} (idx : m=2*l+1) (lg : 30≤l) (od : Odd d) (span : 32*d^2≤2^l)
    (sk : s≤2*m+1) (gap : 5*d<2^s) {P : Finset ℕ} (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*d*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ e i : ℕ, e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P\T,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have fact : F*(G/5)=(4^m+1)/5 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    rw [show 5*(F*(G/5))=F*(5*(G/5)) by ring,Nat.mul_div_cancel' gs,Nat.mul_div_cancel' five]
    exact factor_pair om
  have pm : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; ring
  have bal : F*(G/5)*(∏q∈P,(q+1))=2^(2*m+1-s)*d*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^s by positivity)
    calc _ = ((4^m+1)/5)*2^s*(∏q∈P,(q+1)) := by rw [fact]; ring
         _ = 2^(2*m+1)*d*(∏q∈P,q) := flat
         _ = (2^s*2^(2*m+1-s))*d*(∏q∈P,q) := by rw [←pow_add,show s+(2*m+1-s)=2*m+1 by omega]
         _ = _ := by ring
  have num : (4^m+1)*2^s*(∏q∈P,(q+1))=4^m*(10*d)*(∏q∈P,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈P,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [flat,pm]; ring
  have pr q (h : q∈P) := (ord q h).1
  obtain ⟨cap,_⟩:=abundance_bound od.pos pr num
  obtain ⟨T,sub,i,_,e,ed,eq,comp⟩:=split od ord bal
  have heft := output_bounds (N:=2^s) (M:=10*d) (by positivity) sub pr (by exact_mod_cast cap.le) eq
  have low : 2^m+1≤F+2^(l+1) := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  have high : F≤2^m+2^(l+1)+1 := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  obtain ⟨index,disc⟩:=allocation_index idx lg od.pos ed span gap low high heft.1 heft.2
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have et : e≠1 := by
    rintro rfl
    rw [show Nat.log 2 1=0 by decide,Nat.add_zero] at index
    rw [←index,mul_one] at eq
    exact OMA.GeneralComponent.F_pure_impossible idx (by omega) (fun q h=>pr q (sub h)) eq
  have lt : e<d := by
    apply lt_of_le_of_ne (Nat.le_of_dvd od.pos ed)
    intro same
    subst e
    rw [Nat.div_self ep,mul_one] at comp
    have ub : (∏q∈P,(1+1/(q:ℚ)))*1≤(2:ℕ) := by
      have g : (10*d:ℕ)<2*2^s := by omega
      have gg : (10:ℚ)*d<2*((2^s:ℕ):ℚ) := by exact_mod_cast g
      have z : (0:ℚ)<((2^s:ℕ):ℚ) := by positivity
      rw [mul_one]
      exact (lt_of_mul_lt_mul_right (cap.trans gg) z.le).le
    obtain ⟨lo,hi⟩:=output_bounds (M:=2) (N:=1) (by decide) (T:=P\T) sdiff_subset pr (by simpa using ub) comp
    exact right_impossible idx lg (fun q h=>⟨pr q (sdiff_subset h),(ord q (sdiff_subset h)).2.1⟩) comp lo (by simpa using hi)
  exact ⟨T,sub,e,i,ed,by omega,lt,index,disc,eq,comp⟩

end OMA.ResidualGaussian

/- Two explicit windows for the abundances of complementary Gaussian subforests. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins12 {m l : ℕ} (idx : m=2*l+1) (big : 50≤l) :
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000000000001*2^m) ∧
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000000000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window12 {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999999999*X≤10000000000000*C) (upper : 10000000000000*C≤10000000000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999999999*(X:ℚ)≤10000000000000*C := by exact_mod_cast lower
  have u : 10000000000000*(C:ℚ)≤10000000000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


theorem left_window {m l i e : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (_ep : 0<e) (ix : m=i+Nat.log 2 e) {L : Finset ℕ} (pr : ∀q∈L,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q)) :
    |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  obtain ⟨lo,hi⟩:=(margins12 idx large).1
  change 9999999999999*2^m≤10000000000000*F at lo
  have fp : 0<F := by have:=Nat.two_pow_pos m; omega
  have limit : e≤2*(2:ℕ)^(Nat.log 2 e) := by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) e
    rw [pow_succ] at z
    omega
  apply window12 (k:=2^Nat.log 2 e) (b:=e) pr fp (by positivity) limit lo hi
  change F*(∏q∈L,(q+1))=_ at eq
  rw [show (2:ℕ)^m=2^i*2^Nat.log 2 e by rw [←pow_add,←ix]]
  linear_combination (2^Nat.log 2 e)*eq

theorem right_window {m l i d e s : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (ix : m=i+Nat.log 2 e) (sk : s+i≤2*m+1)
    (limit : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s)
    {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have g : G=5*(G/5) := (Nat.mul_div_cancel' gs).symm
  obtain ⟨lo,hi⟩:=(margins12 idx large).2
  change 9999999999999*2^m≤10000000000000*G at lo
  have gp : 0<G := by have:=Nat.two_pow_pos m; omega
  apply window12 (k:=2^s) (b:=5*2^(Nat.log 2 e+1)*(d/e)) pr gp (by positivity) limit lo hi
  change (G/5)*(∏q∈R,(q+1))=_ at eq
  have shift : (2:ℕ)^s*2^(2*m+1-s-i)=2^m*2^(Nat.log 2 e+1) := by
    rw [←pow_add,←pow_add]; congr 1; omega
  calc _ = 5*2^s*((G/5)*(∏q∈R,(q+1))) := by
              conv_lhs => rw [g]
              ring
       _ = (2^s*2^(2*m+1-s-i))*(5*(d/e)*(∏q∈R,q)) := by rw [eq]; ring
       _ = _ := by rw [shift]; ring

end OMA.ResidualGaussian

/- Numerical fixed-core certificates can retain the ordinary primes removed before the Gaussian split. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem explicit {c U d s m l : ℕ} {P T O : Finset ℕ}
    (hc : 0<c) (cu : c≤U) (idx : m=2*l+1) (large : 30≤l) (od : Odd d)
    (span : 32*d^2≤2^l) (sk : s≤2*m+1) (gx : 5*d<2^s)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q))
    (ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    (cf : ∀q∈O,q∣c ∨ q∈T)
    (num : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); N/N.gcd D=2^s)
    (den : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); D/N.gcd D=5*d) :
    ∃ L R : Finset ℕ, ∃ e i : ℕ, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ ¬q∣d ∧ q∉O) ∧
      e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) := by
  classical
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have sub := OMA.ResidualClosure.support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨qp,n2,out,root⟩:=ct q qt
    exact ⟨qp,n2,out,root.imp (fun h=>h.trans (Nat.mul_dvd_mul_right five U)) id⟩)
  let Q:=P\T
  obtain ⟨_,_,qs,eq⟩ := OMA.ResidualClosure.normalize hc cu ord flat sub
  dsimp only at num den
  rw [num,den] at eq
  rw [den] at qs
  have ordinary (q : ℕ) (h : q∈Q) := And.intro (qs q h).1 (And.intro (qs q h).2.1
    (fun (h' : q∣d)=>(qs q h).2.2 (dvd_mul_of_dvd_right h' 5)))
  have no (q : ℕ) (h : q∈Q) (inO : q∈O) : False := by
    rcases cf q inO with dv|mem
    · exact (ord q (sdiff_subset h)).2.2 dv
    · exact (mem_sdiff.mp h).2 mem
  have clean : ((4^m+1)/5)*2^s*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*((4^m+1)/5))*2^s*(∏q∈Q,(q+1)) := by ring
         _ = _ := by rw [Nat.mul_div_cancel' five]; dsimp [Q]; linear_combination eq
  obtain ⟨L,ls,e,i,ed,one,lt,ix,disc,left,right⟩:=proper idx large od span sk gx ordinary clean
  refine ⟨L,Q\L,e,i,?_,ed,one,lt,ix,disc,left,right⟩
  intro q h
  have mem: q∈Q := (mem_union.mp h).elim (fun h=>ls h) (fun h=>sdiff_subset h)
  exact ⟨(ordinary q mem).1,(ordinary q mem).2.1,(ordinary q mem).2.2,no q mem⟩

end OMA.ResidualGaussian

/- Checked Gaussian component gap for fixed core 2187 and divisor allocation 3. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap2187_3 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣3)
    (flat : C*(∏q∈Q,(q+1))=2^j*3*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({3,5,23,137,547}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(3/2:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,11,2,7}:Finset ℕ))
    (lo:=(1499999/1000000:ℚ)) (hi:=(1500001/1000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(8,[7]),(24,[11,13]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[31]),(43,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 2187 and divisor allocation 9. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap2187_9 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣9)
    (flat : C*(∏q∈Q,(q+1))=2^j*9*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({3,5,23,137,547}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(9/8:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,5,11,2,23,13,17,41,37,181,19,31,47}:Finset ℕ))
    (lo:=(1124999/1000000:ℚ)) (hi:=(1125001/1000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(43,[11,17,31]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3980,[751,1033]),(13276,[6007,8191]),(21017,[8191]),(34470,[16381]),(46773,[]),(24252,[16381]),(29759,[]),(7404,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(55,[31]),(174,[61,67,127]),(512,[127,271,487]),(1816,[271,487,1087]),(8192,[1951,8191]),(12394,[8191]),(22098,[15607,16381]),(26850,[16381]),(32768,[]),(26580,[]),(9149,[]),(2550,[1087]),(4184,[]),(2048,[1951]),(2048,[]),(536,[487]),(739,[541]),(1122,[]),(512,[]),(489,[127]),(1263,[991]),(1604,[]),(396,[271]),(512,[]),(97,[47,61,71]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[]),(128,[71,127]),(125,[]),(143,[]),(83,[])] (by decide +kernel)

end OMA.GaussianCensus

/- A uniform binary-exponent bound for the fixed core 2187. -/
namespace OMA.GaussianCensus
open Finset

theorem core2187 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣2187)
    (eq : (2^a+1)*2188*(∏q∈S,(q+1))=2^(a+1)*2187*(∏q∈S,q)) : a≤198 := by
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1:=rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  by_contra! gt
  have big : 50≤l := by omega
  have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
  rw [pow,ax] at eq
  let T:=({5,23,137,547}:Finset ℕ)
  let O:=({3,5,23,137,547}:Finset ℕ)
  have ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣2187 ∧ (q∣5*2188 ∨ ∃r∈T,q<r ∧ q∣r+1) := by
    decide +kernel
  have cf : ∀q∈O,q∣2187 ∨ q∈T := by decide +kernel
  have span : 32*81^2≤2^l := (by decide : 32*81^2≤2^50).trans (Nat.pow_le_pow_right (by decide) big)
  obtain ⟨L,R,e,i,ordinary,ed,one,under,ix,disc,left,right⟩:=OMA.ResidualGaussian.explicit
    (s:=9) (d:=81) (by decide : 0<2187) (by decide : 2187≤2188) idx (by omega) (by decide) span
    (by omega : 9≤2*m+1) (by decide) ord eq ct cf (by decide +kernel) (by decide +kernel)
  have pl (q : ℕ) (h : q∈L) : q.Prime ∧ q≠2 ∧ ¬q∣e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_left R h)
    exact ⟨p,n2,fun dv=>nod (dv.trans ed)⟩
  have pr (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣81/e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_right L h)
    exact ⟨p,n2,fun dv=>nod (dv.trans (show 81/e∣81 from ⟨e,(Nat.div_mul_cancel ed).symm⟩))⟩
  have ol (q : ℕ) (h : q∈L) : q∉O := (ordinary q (mem_union_left R h)).2.2.2
  have orr (q : ℕ) (h : q∈R) : q∉O := (ordinary q (mem_union_right L h)).2.2.2
  have dl : ∀ e∈(Nat.divisors 81), 1<e → e<81 → 2^9*e≤10*81*2^(Nat.log 2 e) →
      e=3 ∨ e=9 := by decide +kernel
  rcases dl e (Nat.mem_divisors.mpr ⟨ed,by decide⟩) one under disc with rfl|rfl
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap2187_3 pl left ol
    have target : ((((3:ℕ):ℚ))/((2^Nat.log 2 3:ℕ):ℚ))=(3/2:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap2187_9 pl left ol
    have target : ((((9:ℕ):ℚ))/((2^Nat.log 2 9:ℕ):ℚ))=(9/8:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 5. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_5 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5)
    (flat : C*(∏q∈Q,(q+1))=2^j*5*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(5/4:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,2,11,23}:Finset ℕ))
    (lo:=(1249999/1000000:ℚ)) (hi:=(1250001/1000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(17,[7]),(61,[13,19]),(416,[103,127]),(915,[823]),(1266,[]),(969,[]),(128,[37,127]),(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 11. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_11 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣11)
    (flat : C*(∏q∈Q,(q+1))=2^j*11*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(11/8:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,5,2,23,11,17,41,19,31,37,181}:Finset ℕ))
    (lo:=(1374999/1000000:ℚ)) (hi:=(1375001/1000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(10,[3,7]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3979,[751,1033]),(13271,[6007,8191]),(21005,[8191]),(34446,[16381]),(46729,[]),(24240,[16381]),(29741,[]),(7401,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(32,[13]),(46,[43]),(63,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 25. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_25 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣121)
    (flat : C*(∏q∈Q,(q+1))=2^j*121*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(605/512:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,2,11,23,17,29,229,19,31,43,71,13,37,101}:Finset ℕ))
    (lo:=(9453117/8000000:ℚ)) (hi:=(9453133/8000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(32,[7]),(219,[43,127]),(673,[127,223,307,601]),(3683,[601,1231,1777,3583]),(8192,[1201,8191]),(156362,[38431,131071]),(485743,[131071]),(887474,[524287]),(1407063,[1048573]),(1625138,[]),(260221,[]),(12071,[]),(4410,[]),(3727,[]),(4225,[]),(1351,[]),(707,[613]),(992,[]),(601,[]),(408,[223,241,307]),(512,[241]),(512,[]),(387,[]),(366,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 55. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_55 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣55)
    (flat : C*(∏q∈Q,(q+1))=2^j*55*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(275/256:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,2,11,19,17}:Finset ℕ))
    (lo:=(4296871/4000000:ℚ)) (hi:=(4296879/4000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(84,[19,43]),(278,[127,151]),(546,[151]),(1367,[]),(512,[]),(128,[127]),(173,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 275. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_275 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣275)
    (flat : C*(∏q∈Q,(q+1))=2^j*275*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(275/256:ℚ)|≤1/1000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,2,5,11,23,17,19,13,31}:Finset ℕ))
    (lo:=(4296871/4000000:ℚ)) (hi:=(4296879/4000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(126,[19,43,109]),(417,[109,127,151,379]),(512,[127,151]),(2048,[607]),(4576,[1213]),(8192,[8191]),(12501,[]),(1291,[]),(728,[151,379,439,607]),(1823,[439,1279,1759]),(2048,[877]),(2893,[1753]),(3990,[]),(2048,[]),(1759,[]),(719,[]),(689,[607]),(849,[]),(857,[]),(512,[439]),(512,[]),(379,[]),(141,[127]),(230,[199]),(201,[]),(109,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 75625 and divisor allocation 605. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap75625_605 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣605)
    (flat : C*(∏q∈Q,(q+1))=2^j*605*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,11,31,61,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(605/512:ℚ)|≤1/1000000000000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  let chunks : List (List (ℕ×List ℕ)) := [[(42,[7,19]),(291,[43,109,127,139,223,241]),(898,[109,127,139,223,307,439,601,769,859]),(6787,[3583,5503]),(8192,[5503,8191]),(8595,[8191]),(13888,[]),(10558,[]),(8192,[8191]),(9356,[]),(4601,[439,601,769,859,1231,1279,1759,1777,2239,2539,3079,3583]),(33121,[5503,8191,9631,28447])],
    [(131072,[28447,77041,131071]),(143357,[56893,131071]),(247147,[131071]),(480549,[]),(233752,[]),(128042,[]),(144141,[]),(83707,[9631,16381,28447]),(243866,[77047,131071]),(403511,[131071,262111]),(606497,[262111,524287]),(789081,[524221,524287])],
    [(928903,[524287]),(1354702,[1048573]),(1518150,[]),(1114659,[1048573]),(1222999,[]),(823001,[]),(499662,[]),(397210,[262111]),(468156,[]),(132299,[28447,131071]),(197853,[56893,131071]),(349997,[131071])],
    [(524288,[524287]),(681348,[604063]),(626697,[]),(304835,[]),(176582,[154111]),(162686,[]),(94886,[56893]),(119877,[]),(43568,[]),(32768,[]),(10183,[1201,1279,1759,2539,5119,7039,8191,10159]),(203984,[24019,38431,40639,81919,96079,131071,132109])],
    [(2097152,[524287]),(7669645,[1048573,5722111]),(22370273,[5722111]),(32812564,[]),(6909956,[]),(524288,[81919,131071,524287]),(1514306,[524287,655351]),(2247957,[655351,1048573]),(3421627,[1048573]),(5078952,[]),(2861387,[]),(2097152,[])],
    [(1014134,[524287]),(1508811,[1048573,1310719]),(1714383,[1310719]),(1924105,[]),(1668906,[]),(641738,[]),(410616,[131071]),(709576,[524287]),(1067578,[1048573]),(1188591,[]),(296168,[131071]),(515935,[])],
    [(208256,[131071]),(377691,[]),(316562,[132109]),(249793,[]),(132109,[]),(109906,[19231,40927]),(210757,[38461,40927,131071]),(524288,[131071,307687,524287]),(1160015,[307687,524287]),(1862012,[524287]),(2645463,[1048573,2619391]),(3349717,[2619391])],
    [(3749269,[]),(2888573,[]),(1787514,[1048573,1230751,1692283]),(2083494,[1230751,1692283]),(2097152,[]),(1934745,[]),(2033649,[]),(1692283,[]),(615387,[524287]),(901502,[]),(697221,[]),(524288,[81853,131071,524287])],
    [(1428664,[524287]),(2098561,[1048573]),(2623643,[]),(981628,[524287]),(1449309,[1048573]),(1637972,[]),(628566,[]),(329717,[]),(131072,[81853,131071]),(150077,[131071]),(218931,[]),(172731,[])],
    [(27608,[3517,8191,14071,19231]),(317869,[112543,131071,307711]),(524288,[131071,307711,524287]),(1202574,[307711,524287]),(2097152,[524287]),(3893875,[1048573]),(6194024,[4194271]),(7267237,[]),(2097152,[1048573]),(2097152,[]),(543872,[524287]),(876744,[])],
    [(646493,[]),(524288,[307711,524287]),(651039,[524287]),(963326,[893317]),(893317,[]),(733649,[]),(383978,[]),(48803,[14071,16381,19231]),(86153,[16381,19231]),(163330,[19231,131071]),(3408467,[524287]),(14124958,[9846271])],
    [(16490617,[]),(241831,[]),(137867,[38461,131071]),(249789,[131071]),(409875,[262111,307687]),(485850,[307687]),(524288,[524221,524287]),(524288,[524287]),(673814,[]),(608623,[]),(472867,[]),(198422,[])],
    [(77761,[19231]),(131072,[38461,131071]),(190258,[131071]),(290539,[]),(165512,[]),(71476,[38461]),(93103,[]),(32768,[19231]),(36824,[]),(32768,[]),(15311,[5077,8191]),(30777,[8191,19231])],
    [(56521,[16381,19231]),(99382,[19231]),(175186,[38461,131071]),(406795,[131071,307687]),(612443,[307687,524287]),(764643,[524287,720763]),(1074243,[720763,1048573]),(1022157,[]),(1174516,[]),(720763,[]),(832137,[720763]),(767266,[])],
    [(487333,[]),(262906,[]),(89342,[38461]),(125897,[]),(32768,[]),(29650,[16381,19231]),(32768,[19231]),(35486,[]),(32768,[]),(13552,[8191]),(21356,[16381,19231]),(24557,[19231])],
    [(28152,[]),(24023,[]),(9323,[8191]),(15340,[]),(15070,[10159]),(14156,[]),(10159,[]),(6866,[5503,6151]),(8192,[6151,8191]),(8192,[8191]),(11726,[]),(9470,[])],
    [(8192,[8191]),(9260,[]),(7921,[1231,1777,3583,6871]),(12693,[6871,8191]),(18339,[8191]),(32768,[16381]),(37609,[]),(22817,[16381]),(27627,[27487]),(31596,[]),(8309,[6871,8191]),(10406,[8191])],
    [(17601,[16381]),(20332,[]),(13333,[]),(8192,[6871,8191]),(9301,[8191]),(13550,[]),(11318,[]),(8192,[8191]),(9832,[]),(5877,[1279,2539,5119,5503]),(9361,[2557,5503,8191]),(17256,[5113,5503,8191])],
    [(29846,[5503,8191]),(51609,[8191,40903]),(199596,[40903,131071]),(389809,[131071,262111,312673]),(537737,[262111,312673,524287]),(648628,[312673,524221,524287]),(653493,[524221,524287]),(746559,[524287]),(1044619,[]),(895855,[]),(723196,[524287]),(953311,[])],
    [(843717,[]),(524288,[524287]),(697261,[]),(685992,[]),(457908,[312673]),(429179,[]),(356262,[]),(282539,[262111]),(310424,[]),(61273,[]),(46591,[16381,40903]),(65108,[40903])],
    [(77433,[]),(52580,[]),(28379,[8191]),(43765,[16381]),(59719,[]),(29281,[16381]),(32768,[]),(11889,[8191]),(18155,[16381]),(20417,[]),(13652,[]),(6201,[5077,5503])],
    [(7785,[5503]),(8192,[8191]),(10787,[]),(7634,[]),(6861,[5503]),(8127,[]),(6782,[]),(7185,[1777,2557,3583,5503]),(8192,[2557,5503,8191]),(11220,[5113,5503,8191]),(15460,[5503,8191]),(23826,[8191])],
    [(35416,[16381]),(45184,[40903]),(50795,[]),(25291,[16381]),(29909,[]),(15057,[8191]),(24435,[16381]),(28719,[]),(16922,[16381]),(18871,[]),(8674,[8191]),(12496,[])],
    [(10184,[]),(8192,[3583,5113,5503,8191]),(10035,[5113,5503,8191]),(12485,[5503,8191]),(16148,[8191]),(24134,[16381]),(27512,[]),(17675,[16381]),(19422,[]),(12272,[8191]),(17322,[16381]),(18996,[])],
    [(13723,[]),(9259,[5503,8191]),(11132,[8191]),(15459,[]),(12527,[9631]),(11708,[]),(9142,[8191]),(12348,[]),(10403,[9631]),(9631,[]),(8192,[5503,8191]),(8293,[8191])],
    [(11073,[]),(9483,[]),(8192,[8191]),(8806,[]),(4985,[1777,3517,3583]),(5756,[3517,5503]),(7914,[5503]),(8192,[8191]),(10972,[]),(6970,[]),(6057,[3583,5503]),(7680,[5503])],
    [(8192,[8191]),(9875,[]),(7023,[]),(6033,[5503]),(6991,[]),(4967,[4729]),(4729,[]),(4633,[]),(4496,[3583]),(5332,[5077]),(6137,[5503]),(7131,[])],
    [(3246,[]),(5279,[4729,5119]),(4729,[]),(5886,[5503]),(6591,[]),(2107,[]),(1801,[439,859,1279,1759,1783]),(2048,[877,1783]),(2821,[1753,1783]),(3854,[1783]),(6022,[5503]),(7365,[])],
    [(3830,[]),(2218,[]),(1830,[1783]),(2048,[]),(2048,[1783]),(2048,[]),(1759,[]),(2048,[]),(1060,[613,859]),(1487,[859,1279]),(1393,[]),(1845,[])],
    [(889,[]),(904,[601,877]),(804,[]),(1091,[]),(828,[]),(769,[]),(859,[]),(327,[127,223,307]),(536,[223,307]),(766,[]),(514,[]),(432,[])],
    [(307,[]),(509,[139,223,241,307,439]),(512,[241,277]),(512,[277]),(656,[]),(602,[]),(512,[241,439]),(518,[]),(512,[]),(512,[]),(488,[439]),(439,[])],
    [(461,[]),(296,[241,277]),(248,[]),(359,[]),(348,[241]),(318,[]),(257,[]),(66,[37,43]),(92,[43,73]),(128,[73,127]),(130,[127]),(208,[])],
    [(154,[]),(117,[]),(88,[])]]
  apply OMA.MultiPrimePrefix.segment_by (OMA.MultiPrimePrefix.gcd_reject ({31652297750061087482361,83791793883974570095,3189680292008188629749,10296515671824106766,3,5,7,2,11,13,17,43,23}:Finset ℕ))
    (lo:=(1181640624999/1000000000000:ℚ)) (hi:=(1181640625001/1000000000000:ℚ)) (by decide) pr flat off (by linarith) (by linarith)
    (show ∃z∈([(2,∅)]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2 from ⟨_,List.mem_singleton_self _,init⟩)
    (by simp : ¬∃z∈([]:List (ℕ×Finset ℕ)),Q.filter (fun r=>r≤z.1)=z.2) chunks
  · decide +kernel
  · intro idx lim
    change idx<33 at lim
    interval_cases idx <;> decide +kernel

end OMA.GaussianCensus

/- A uniform binary-exponent bound for the fixed core 75625. -/
namespace OMA.GaussianCensus
open Finset

theorem core75625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣75625)
    (eq : (2^a+1)*76372*(∏q∈S,(q+1))=2^(a+1)*75625*(∏q∈S,q)) : a≤198 := by
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1:=rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  by_contra! gt
  have big : 50≤l := by omega
  have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
  rw [pow,ax] at eq
  let T:=({31,61,79,157,313}:Finset ℕ)
  let O:=({5,11,31,61,79,157,313}:Finset ℕ)
  have ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣75625 ∧ (q∣5*76372 ∨ ∃r∈T,q<r ∧ q∣r+1) := by
    decide +kernel
  have cf : ∀q∈O,q∣75625 ∨ q∈T := by decide +kernel
  have span : 32*3025^2≤2^l := (by decide : 32*3025^2≤2^50).trans (Nat.pow_le_pow_right (by decide) big)
  obtain ⟨L,R,e,i,ordinary,ed,one,under,ix,disc,left,right⟩:=OMA.ResidualGaussian.explicit
    (s:=14) (d:=3025) (by decide : 0<75625) (by decide : 75625≤76372) idx (by omega) (by decide) span
    (by omega : 14≤2*m+1) (by decide) ord eq ct cf (by decide +kernel) (by decide +kernel)
  have pl (q : ℕ) (h : q∈L) : q.Prime ∧ q≠2 ∧ ¬q∣e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_left R h)
    exact ⟨p,n2,fun dv=>nod (dv.trans ed)⟩
  have pr (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣3025/e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_right L h)
    exact ⟨p,n2,fun dv=>nod (dv.trans (show 3025/e∣3025 from ⟨e,(Nat.div_mul_cancel ed).symm⟩))⟩
  have ol (q : ℕ) (h : q∈L) : q∉O := (ordinary q (mem_union_left R h)).2.2.2
  have orr (q : ℕ) (h : q∈R) : q∉O := (ordinary q (mem_union_right L h)).2.2.2
  have dl : ∀ e∈(Nat.divisors 3025), 1<e → e<3025 → 2^14*e≤10*3025*2^(Nat.log 2 e) →
      e=5 ∨ e=11 ∨ e=25 ∨ e=55 ∨ e=275 ∨ e=605 := by decide +kernel
  rcases dl e (Nat.mem_divisors.mpr ⟨ed,by decide⟩) one under disc with rfl|rfl|rfl|rfl|rfl|rfl
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap75625_5 pl left ol
    have target : ((((5:ℕ):ℚ))/((2^Nat.log 2 5:ℕ):ℚ))=(5/4:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap75625_11 pl left ol
    have target : ((((11:ℕ):ℚ))/((2^Nat.log 2 11:ℕ):ℚ))=(11/8:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.right_window idx big ix (by omega : 14+i≤2*m+1) (by decide +kernel) (fun q h=>(pr q h).1) right
    apply gap75625_25 pr right orr
    have target : (((5*2^(Nat.log 2 25+1)*(3025/25):ℕ):ℚ)/((2^14:ℕ):ℚ))=(605/512:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.right_window idx big ix (by omega : 14+i≤2*m+1) (by decide +kernel) (fun q h=>(pr q h).1) right
    apply gap75625_55 pr right orr
    have target : (((5*2^(Nat.log 2 55+1)*(3025/55):ℕ):ℚ)/((2^14:ℕ):ℚ))=(275/256:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap75625_275 pl left ol
    have target : ((((275:ℕ):ℚ))/((2^Nat.log 2 275:ℕ):ℚ))=(275/256:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
  · have close:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    apply gap75625_605 pl left ol
    have target : ((((605:ℕ):ℚ))/((2^Nat.log 2 605:ℕ):ℚ))=(605/512:ℚ) := by decide +kernel
    rw [target] at close
    exact close.trans (by norm_num)
end OMA.GaussianCensus

/- Numerical fixed-core certificates can retain the ordinary primes removed before the Gaussian split. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem explicit_disjoint {c U d s m l : ℕ} {P T O : Finset ℕ}
    (hc : 0<c) (cu : c≤U) (idx : m=2*l+1) (large : 30≤l) (od : Odd d)
    (span : 32*d^2≤2^l) (sk : s≤2*m+1) (gx : 5*d<2^s)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q))
    (ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    (cf : ∀q∈O,q∣c ∨ q∈T)
    (num : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); N/N.gcd D=2^s)
    (den : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); D/N.gcd D=5*d) :
    ∃ L R : Finset ℕ, ∃ e i : ℕ, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ ¬q∣d ∧ q∉O) ∧
      Disjoint L R ∧ e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) := by
  classical
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have sub := OMA.ResidualClosure.support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨qp,n2,out,root⟩:=ct q qt
    exact ⟨qp,n2,out,root.imp (fun h=>h.trans (Nat.mul_dvd_mul_right five U)) id⟩)
  let Q:=P\T
  obtain ⟨_,_,qs,eq⟩ := OMA.ResidualClosure.normalize hc cu ord flat sub
  dsimp only at num den
  rw [num,den] at eq
  rw [den] at qs
  have ordinary (q : ℕ) (h : q∈Q) := And.intro (qs q h).1 (And.intro (qs q h).2.1
    (fun (h' : q∣d)=>(qs q h).2.2 (dvd_mul_of_dvd_right h' 5)))
  have no (q : ℕ) (h : q∈Q) (inO : q∈O) : False := by
    rcases cf q inO with dv|mem
    · exact (ord q (sdiff_subset h)).2.2 dv
    · exact (mem_sdiff.mp h).2 mem
  have clean : ((4^m+1)/5)*2^s*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*((4^m+1)/5))*2^s*(∏q∈Q,(q+1)) := by ring
         _ = _ := by rw [Nat.mul_div_cancel' five]; dsimp [Q]; linear_combination eq
  obtain ⟨L,ls,e,i,ed,one,lt,ix,disc,left,right⟩:=proper idx large od span sk gx ordinary clean
  refine ⟨L,Q\L,e,i,?_,Finset.disjoint_left.mpr (fun _ hl hr=>(Finset.mem_sdiff.mp hr).2 hl),ed,one,lt,ix,disc,left,right⟩
  intro q h
  have mem: q∈Q := (mem_union.mp h).elim (fun h=>ls h) (fun h=>sdiff_subset h)
  exact ⟨(ordinary q mem).1,(ordinary q mem).2.1,(ordinary q mem).2.2,no q mem⟩

end OMA.ResidualGaussian

/- Checked Gaussian component gap for fixed core 625 and divisor allocation 7. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap625_7 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5)
    (flat : C*(∏q∈Q,(q+1))=2^j*5*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,7,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(5/4:ℚ)|≤1/10000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2}:Finset ℕ))
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(17,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 625 and divisor allocation 31. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap625_31 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5)
    (flat : C*(∏q∈Q,(q+1))=2^j*5*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,31,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(5/4:ℚ)|≤1/10000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,2,11,23}:Finset ℕ))
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(17,[7]),(61,[13,19]),(419,[103,127]),(932,[823]),(1298,[1279]),(1739,[]),(982,[]),(128,[37,127]),(512,[127,223]),(2048,[1777]),(2048,[]),(711,[]),(245,[151,223]),(335,[223]),(447,[]),(300,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Checked Gaussian component gap for fixed core 625 and divisor allocation 731. -/
namespace OMA.GaussianCensus
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem gap625_731 {Q : Finset ℕ} {C j : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣5)
    (flat : C*(∏q∈Q,(q+1))=2^j*5*(∏q∈Q,q))
    (off : ∀q∈Q,q∉({5,7,31,79,157,313}:Finset ℕ)) :
    ¬|(∏q∈Q,(1+1/(q:ℚ)))-(25/16:ℚ)|≤1/10000 := by
  intro near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  have init : Q.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q qm
    obtain ⟨h,le⟩:=mem_filter.mp qm
    have p:=(pr q h).1.two_le
    have q2:=(pr q h).2.1
    omega
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,5,2,11,19,17}:Finset ℕ))
    (lo:=(1953/1250:ℚ)) (hi:=(7813/5000:ℚ)) (by decide) pr flat off (by linarith) (by linarith) init
    [(8,[3]),(32,[11,19,23,29]),(84,[19,43]),(279,[127,151]),(550,[151]),(1387,[]),(512,[]),(128,[127]),(173,[]),(48,[23,37,47]),(98,[37]),(128,[73,127]),(216,[127]),(512,[367]),(512,[]),(247,[]),(71,[47]),(112,[73]),(128,[127]),(187,[]),(65,[]),(44,[]),(32,[])] (by decide +kernel)

end OMA.GaussianCensus

/- Uniform exponent bounds for the last two small prime-power cores. -/
namespace OMA.GaussianCensus
open Finset

theorem core25 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣25)
    (eq : (2^a+1)*26*(∏q∈S,(q+1))=2^(a+1)*25*(∏q∈S,q)) : a≤198 := by
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1:=rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  by_contra! gt
  have big : 50≤l := by omega
  have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
  rw [pow,ax] at eq
  let T:=({7,13}:Finset ℕ)
  let O:=({5,7,13}:Finset ℕ)
  have ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣25 ∧ (q∣5*26 ∨ ∃r∈T,q<r ∧ q∣r+1) := by
    decide +kernel
  have cf : ∀q∈O,q∣25 ∨ q∈T := by decide +kernel
  have span : 32*5^2≤2^l := (by decide : 32*5^2≤2^50).trans (Nat.pow_le_pow_right (by decide) big)
  obtain ⟨L,R,e,i,ordinary,dis,ed,one,under,ix,disc,left,right⟩:=OMA.ResidualGaussian.explicit_disjoint
    (s:=5) (d:=5) (by decide : 0<25) (by decide : 25≤26) idx (by omega) (by decide) span
    (by omega : 5≤2*m+1) (by decide) ord eq ct cf (by decide +kernel) (by decide +kernel)
  exact (show ∀e∈(5:ℕ).divisors,1<e→e<5→False from by decide +kernel) e (Nat.mem_divisors.mpr ⟨ed,by decide⟩) one under

theorem core625 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣625)
    (eq : (2^a+1)*626*(∏q∈S,(q+1))=2^(a+1)*625*(∏q∈S,q)) : a≤198 := by
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1:=rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  by_contra! gt
  have big : 50≤l := by omega
  have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
  rw [pow,ax] at eq
  let T:=({79,157,313}:Finset ℕ)
  let O:=({5,79,157,313}:Finset ℕ)
  have ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣625 ∧ (q∣5*626 ∨ ∃r∈T,q<r ∧ q∣r+1) := by
    decide +kernel
  have cf : ∀q∈O,q∣625 ∨ q∈T := by decide +kernel
  have span : 32*25^2≤2^l := (by decide : 32*25^2≤2^50).trans (Nat.pow_le_pow_right (by decide) big)
  obtain ⟨L,R,e,i,ordinary,dis,ed,one,under,ix,disc,left,right⟩:=OMA.ResidualGaussian.explicit_disjoint
    (s:=7) (d:=25) (by decide : 0<625) (by decide : 625≤626) idx (by omega) (by decide) span
    (by omega : 7≤2*m+1) (by decide) ord eq ct cf (by decide +kernel) (by decide +kernel)
  have pl (q : ℕ) (h : q∈L) : q.Prime ∧ q≠2 ∧ ¬q∣e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_left R h)
    exact ⟨p,n2,fun dv=>nod (dv.trans ed)⟩
  have pr (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣25/e := by
    obtain ⟨p,n2,nod,_⟩:=ordinary q (mem_union_right L h)
    exact ⟨p,n2,fun dv=>nod (dv.trans (show 25/e∣25 from ⟨e,(Nat.div_mul_cancel ed).symm⟩))⟩
  have ol (q : ℕ) (h : q∈L) : q∉O := (ordinary q (mem_union_left R h)).2.2.2
  have orr (q : ℕ) (h : q∈R) : q∉O := (ordinary q (mem_union_right L h)).2.2.2
  have e5 : e=5 := (show ∀z∈(25:ℕ).divisors,1<z→z<25→z=5 from by decide +kernel) e (Nat.mem_divisors.mpr ⟨ed,by decide⟩) one under
  subst e
  have leftNear : |(∏q∈L,(1+1/(q:ℚ)))-5/4|≤1/10000 := by
    have h:=OMA.ResidualGaussian.left_window idx big (by omega) ix (fun q h=>(pl q h).1) left
    rw [show (((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ))=(5/4:ℚ) by decide +kernel] at h
    exact h.trans (by norm_num)
  have rightNear : |(∏q∈R,(1+1/(q:ℚ)))-25/16|≤1/10000 := by
    have h:=OMA.ResidualGaussian.right_window idx big ix (by omega : 7+i≤2*m+1) (by decide +kernel) (fun q h=>(pr q h).1) right
    rw [show (((5*2^(Nat.log 2 5+1)*(25/5):ℕ):ℚ)/((2^7:ℕ):ℚ))=(25/16:ℚ) by decide +kernel] at h
    exact h.trans (by norm_num)
  have seven : 7∈L := by
    by_contra n
    apply gap625_7 pl left _ leftNear
    intro q m e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact n m | exact ol _ m (by decide)
  have thirtyone : 31∈L := by
    by_contra n
    apply gap625_31 pl left _ leftNear
    intro q m e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact n m | exact ol _ m (by decide)
  apply gap625_731 pr right _ rightNear
  intro q m e
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact (Finset.disjoint_left.mp dis seven m) | exact (Finset.disjoint_left.mp dis thirtyone m) | exact orr _ m (by decide)
end OMA.GaussianCensus

namespace OMA.MultiCensus
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap90000 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣1)
    (bal : C*(∏q∈Q,(q+1))=2^t*1*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5}:Finset ℕ))
    (low : (10*(1:ℚ)/8)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(1:ℚ)/8) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,11,7,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(8,[7]),(32,[13,31]),(232,[103,127]),(589,[]),(767,[]),(121,[61]),(128,[127]),(223,[223]),(268,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core1 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣1)
    (flat : (2^a+1)*(∏p∈(1:ℕ).primeFactors,(1+p^(1:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*1*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(1:ℕ).primeFactors,(1+p^(1:ℕ).factorization p))=1 by decide +kernel] at flat
  exact original (T:=({3,5}:Finset ℕ)) (F:=({3,5}:Finset ℕ)) (X:=8) (d:=1) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap90001 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣9)
    (bal : C*(∏q∈Q,(q+1))=2^t*9*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,7}:Finset ℕ))
    (low : (10*(9:ℚ)/64)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(9:ℚ)/64) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(17,[11,17]),(26,[23]),(32,[31]),(39,[]),(17,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core27 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣27)
    (flat : (2^a+1)*(∏p∈(27:ℕ).primeFactors,(1+p^(27:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*27*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(27:ℕ).primeFactors,(1+p^(27:ℕ).factorization p))=28 by decide +kernel] at flat
  exact original (T:=({5,7}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=64) (d:=9) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90001
set_option maxRecDepth 16384 in
theorem core81 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣81)
    (flat : (2^a+1)*(∏p∈(81:ℕ).primeFactors,(1+p^(81:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*81*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(81:ℕ).primeFactors,(1+p^(81:ℕ).factorization p))=82 by decide +kernel] at flat
  exact original (T:=({5,7,41}:Finset ℕ)) (F:=({3,5,7}:Finset ℕ)) (X:=64) (d:=9) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90001
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap90002 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣121)
    (bal : C*(∏q∈Q,(q+1))=2^t*121*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,11,31,61}:Finset ℕ))
    (low : (10*(121:ℚ)/1024)*(2^18/(2^18+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(121:ℚ)/1024) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,7,5,11,23,17,29,229,71,13,19,31,43,41,2,37,101}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(32,[7]),(219,[43,127]),(674,[127,223,307,601]),(3688,[601,1231,1777,3583]),(8192,[1201,8191]),(169472,[38431,131071]),(524288,[131071,524287]),(1323202,[524287]),(2097152,[1048573]),(2348630,[]),(679809,[]),(288032,[]),(12126,[]),(4420,[]),(3734,[]),(4232,[]),(1352,[]),(707,[613]),(993,[]),(601,[]),(408,[223,241,307]),(512,[241]),(512,[]),(387,[]),(366,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core121 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣121)
    (flat : (2^a+1)*(∏p∈(121:ℕ).primeFactors,(1+p^(121:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*121*(∏q∈S,q)) : a<18 := by
  rw [show (∏p∈(121:ℕ).primeFactors,(1+p^(121:ℕ).factorization p))=122 by decide +kernel] at flat
  exact original (T:=({3,5,31,61}:Finset ℕ)) (F:=({3,5,11,31,61}:Finset ℕ)) (X:=1024) (d:=121) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90002
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap90003 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣81)
    (bal : C*(∏q∈Q,(q+1))=2^t*81*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,31,61}:Finset ℕ))
    (low : (10*(81:ℚ)/512)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(81:ℚ)/512) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,7,11,23,17,2}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(23,[7,11,17,23]),(34,[11,13,17,23]),(47,[13,17,23,41,43,47]),(72,[17,23,43,47,53,71]),(98,[23,43,47,67]),(140,[43,67,103,127]),(232,[67,103,127]),(407,[103,127,367]),(555,[127,367]),(1518,[367,823,1471]),(2048,[733,823]),(2775,[823,2143]),(4185,[2143]),(5199,[]),(3187,[]),(2665,[2143]),(3043,[]),(1861,[1471]),(2048,[]),(1693,[]),(684,[]),(616,[367]),(740,[733]),(822,[]),(472,[]),(323,[127,271]),(512,[271,367]),(565,[367,541]),(667,[541]),(761,[733]),(849,[823]),(946,[]),(630,[]),(536,[]),(379,[367]),(435,[]),(376,[271,367]),(436,[367]),(494,[]),(418,[]),(188,[103,127]),(243,[127]),(398,[367]),(446,[]),(288,[]),(168,[127]),(251,[]),(202,[]),(128,[47,67,101,103,127]),(143,[67,103,127]),(195,[103,127]),(254,[127]),(423,[]),(300,[]),(173,[127]),(260,[]),(208,[]),(129,[103,127]),(153,[127]),(224,[191]),(254,[]),(184,[]),(122,[103]),(128,[127]),(161,[]),(128,[127]),(168,[]),(145,[]),(128,[67,103,127]),(128,[103,127]),(147,[127]),(215,[]),(178,[]),(128,[127]),(163,[]),(141,[]),(119,[103]),(128,[127]),(148,[131]),(134,[]),(104,[43,47,71,103]),(128,[47,71,103,127]),(142,[103,127,137]),(165,[127,137]),(226,[137,191]),(219,[]),(251,[]),(150,[]),(192,[137,191]),(181,[]),(209,[]),(137,[]),(128,[103,127]),(128,[127]),(167,[]),(144,[]),(128,[127]),(162,[137]),(150,[]),(144,[137]),(137,[]),(128,[103,127]),(128,[127]),(158,[131,137]),(147,[]),(146,[]),(140,[131,137]),(131,[]),(137,[]),(97,[]),(115,[]),(86,[47,53,71]),(105,[71,103]),(99,[]),(117,[]),(62,[]),(79,[]),(85,[71]),(77,[]),(53,[]),(71,[]),(52,[23,41,43,47]),(71,[43,67]),(89,[67]),(106,[]),(81,[]),(46,[43]),(55,[]),(61,[47]),(72,[67]),(83,[]),(60,[]),(59,[41,43,47]),(55,[43,47]),(65,[47]),(78,[]),(64,[]),(68,[47]),(79,[]),(67,[]),(43,[43]),(49,[47]),(56,[]),(53,[47,53]),(60,[]),(53,[]),(52,[]),(45,[17,23]),(48,[23,47]),(64,[47]),(76,[67]),(89,[]),(54,[]),(55,[47,53]),(62,[]),(53,[]),(33,[23]),(40,[]),(39,[]),(30,[17,23]),(28,[23]),(32,[]),(32,[]),(20,[]),(26,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core243 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣243)
    (flat : (2^a+1)*(∏p∈(243:ℕ).primeFactors,(1+p^(243:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*243*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(243:ℕ).primeFactors,(1+p^(243:ℕ).factorization p))=244 by decide +kernel] at flat
  exact original (T:=({5,31,61}:Finset ℕ)) (F:=({3,5,31,61}:Finset ℕ)) (X:=512) (d:=81) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap90004 {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣32761)
    (bal : C*(∏q∈Q,(q+1))=2^t*32761*(∏q∈Q,q)) (off : ∀q∈Q,q∉({3,5,181,8191,16381}:Finset ℕ))
    (low : (10*(32761:ℚ)/262144)*(2^10/(2^10+1))≤∏q∈Q,(1+1/(q:ℚ)))
    (high : (∏q∈Q,(1+1/(q:ℚ)))≤10*(32761:ℚ)/262144) : False := by
  apply OMA.MultiPrimePrefix.fast_table (Wits:=({3,5,19,11,23,7,2,13}:Finset ℕ)) (by decide) pr bal off low high
    (initial (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) [(32,[7,31]),(93,[13,31]),(512,[103,127]),(1883,[823,1447]),(2048,[1447]),(2520,[]),(2048,[]),(1599,[1447]),(1855,[1663]),(2048,[]),(158,[61,127]),(232,[127,223]),(375,[223]),(451,[]),(267,[]),(233,[223]),(260,[]),(37,[])]
  decide +kernel
set_option maxRecDepth 16384 in
theorem core32761 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣32761)
    (flat : (2^a+1)*(∏p∈(32761:ℕ).primeFactors,(1+p^(32761:ℕ).factorization p))*(∏q∈S,(q+1))=
      2^(a+1)*32761*(∏q∈S,q)) : a<10 := by
  rw [show (∏p∈(32761:ℕ).primeFactors,(1+p^(32761:ℕ).factorization p))=32762 by decide +kernel] at flat
  exact original (T:=({3,5,8191,16381}:Finset ℕ)) (F:=({3,5,181,8191,16381}:Finset ℕ)) (X:=262144) (d:=32761) (by decide) (by decide) (by decide)
    ar ord flat (by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl; all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) gap90004

end OMA.MultiCensus

namespace OMA.Direct198

private theorem word_power {M : Type*} [CommMonoid M] (g : M) (k : ℕ) :
    (let bs:=(List.range (k.log2+1)).map (fun i=>(k>>>i)%2)
     if Nat.ofDigits 2 bs=k then bs.foldr (fun b z=>g^b*(z*z)) 1 else g^k)=g^k := by
  have eval (bs : List ℕ) : bs.foldr (fun b z=>g^b*(z*z)) 1=g^(Nat.ofDigits 2 bs) := by
    induction bs with
    | nil=>simp
    | cons b bs ih=>simp only [List.foldr_cons,ih,Nat.ofDigits_cons]; rw [Nat.mul_comm 2 _,pow_add,pow_mul,pow_two]
  dsimp only
  split
  · rename_i hit; rw [eval,hit]
  · rfl

/-- Lucas's criterion checks each row against prime divisors certified earlier. -/
theorem prime_table (rows : List (ℕ×ℕ)) (known out : List ℕ) (kp : ∀p∈known,p.Prime) :
    let power (n g k : ℕ) :=
      let bs:=(List.range (k.log2+1)).map (fun i=>(k>>>i)%2)
      if Nat.ofDigits 2 bs=k then bs.foldr (fun b (z : ZMod n)=>(g:ZMod n)^b*(z*z)) 1 else (g:ZMod n)^k
    let ok (P : List ℕ) (r : ℕ×ℕ) :=
      let n:=r.1
      let f:=P.filter (fun q=>q∣n-1)
      decide (n-1∣f.prod^(n.log2+1) ∧ power n r.2 (n-1)=1 ∧
        ∀q∈f,power n r.2 ((n-1)/q)≠1)
    let step (P : List ℕ) (r : ℕ×ℕ) := if ok P r then some (r.1::P) else none
    rows.foldlM step known=some out → ∀p∈out,p.Prime := by
  intro power ok step tests
  induction rows generalizing known with
  | nil=>change some known=some out at tests; exact Option.some.inj tests ▸ kp
  | cons r rs ih=>
    by_cases h : ok known r=true
    · have info:=of_decide_eq_true h
      dsimp only [power] at info
      simp only [word_power] at info
      have pr : r.1.Prime := by
        refine lucas_primality _ (r.2:ZMod r.1) info.2.1 ?_
        intro p pp dv
        have div:=pp.dvd_of_dvd_pow (dv.trans info.1)
        obtain ⟨q,hq,pq⟩:=(Prime.dvd_prod_iff pp.prime).mp div
        have eq: p=q := (Nat.prime_dvd_prime_iff_eq pp (kp q (List.mem_filter.mp hq).1)).mp pq
        subst p; exact info.2.2 q hq
      apply ih (r.1::known) (fun p hp=>by
        rcases List.mem_cons.mp hp with rfl|hm
        · exact pr
        · exact kp p hm)
      simpa [List.foldlM_cons,step,h] using tests
    · simp [List.foldlM_cons,step,h] at tests

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- No direct seed with the required ordinary child and dyadic shift divides
a binary source of exponent two modulo four through 198. -/
theorem impossible {a p q : ℕ} (lim : a≤198) (ar : a%4=2) (pp : p.Prime)
    (dvd : p∣1+2^a) (res : p%3=1) (qp : q.Prime)
    (child : (ordCompl[2] (1+q)).Prime) (shift : 32∣1+q) (link : 1+p=2*q) : False := by
  let rows : List (ℕ×ℕ) := [(409,21),(421,2),(431,7),(457,13),(463,3),(499,7),(503,5),(521,3),(523,2),(569,3),(593,3),(601,7),(659,2),(661,2),(683,5),(709,2),(727,5),(733,6),(761,6),(823,3),(829,2),(953,3),(997,7),(1013,3),(1021,10),(1033,5),(1049,3),(1069,6),(1093,5),(1181,7),(1201,11),(1249,7),(1297,10),(1319,13),(1321,13),(1327,3),(1381,2),(1429,6),(1433,3),(1483,2),(1543,5),(1613,3),(1657,11),(1709,3),(1801,11),(1951,3),(2113,5),(2341,7),(2371,2),(2503,3),(2539,2),(2621,2),(2663,5),(2953,13),(3041,3),(3061,6),(3121,7),(3461,2),(3517,2),(3539,2),(3541,7),(3739,7),(3761,3),(3821,3),(3881,13),(4027,3),(4211,6),(4421,3),(4637,2),(4657,15),(4733,5),(5231,7),(5233,10),(5303,5),(5309,2),(5419,3),(5503,3),(5581,6),(5821,6),(5861,3),(6037,5),(6199,3),(6829,2),(7079,7),(8101,6),(8191,17),(8317,6),(8681,15),(8999,7),(9463,3),(9929,3),(9949,2),(10169,3),(10607,5),(11177,3),(12503,5),(12973,14),(13669,6),(14159,13),(14449,22),(14831,11),(15727,3),(19603,2),(21841,11),(23609,6),(25391,7),(26317,6),(29581,10),(30269,3),(34283,2),(37853,2),(38767,5),(42373,5),(44449,13),(46889,3),(49477,11),(51481,17),(51503,5),(54001,11),(54721,11),(63901,7),(63913,13),(66037,2),(68567,5),(75707,2),(76511,7),(78697,5),(83761,11),(100297,13),(101653,5),(109097,3),(109717,5),(121369,7),(131101,17),(148471,3),(157649,3),(160969,11),(174763,17),(174877,5),(178481,3),(181549,6),(185243,2),(192817,5),(235621,10),(246241,11),(265261,6),(268501,6),(279073,10),(281651,6),(312709,7),(384773,3),(408209,3),(451177,5),(500177,3),(519787,2),(525313,5),(550801,19),(567863,5),(577043,2),(593627,2),(612671,11),(658303,6),(855739,2),(1054267,2),(1084219,2),(2796203,5),(2852249,3),(3265673,3),(3456749,3),(3618757,11),(4327489,7),(5521693,5),(5704499,2),(7416361,11),(11540861,2),(12112549,6),(12968821,2),(13063537,5),(13334701,6),(15152453,11),(15358129,7),(16412467,3),(16452031,13),(23650061,3),(25173179,2),(29247661,14),(29491321,17),(34110701,15),(36558773,2),(42875177,3),(43249589,3),(45008489,6),(47392381,6),(69394447,3),(69581623,5),(106979941,6),(107367629,3),(148587949,6),(168410989,7),(178978823,5),(184481113,15),(231769777,5),(369307553,3),(536903681,7),(568210697,3),(586477649,3),(715827883,5),(869467061,3),(916978591,11),(1182468601,14),(1326700741,13),(2559066073,15),(3019242689,6),(3555339061,6),(4959325597,6),(4977454861,13),(4999465853,3),(5585522857,5),(7484047069,10),(10686744839,7),(19707683773,5),(27920807689,7),(40388473189,10),(46202197673,3),(53567812937,3),(104399276341,6),(112756658491,2),(118750098349,6),(209957719973,14),(275415303169,7),(368140581013,6),(394563864677,3),(415878438361,17),(472287102421,10),(667055378149,6),(1100639243449,13),(1759217765581,6),(2932031007403,3),(3630105520141,6),(4981857697937,5),(5415624023749,6),(8463901912489,17),(9739278030221,3),(15975607282273,5),(17637260034881,3),(70334392823809,19),(76096559910757,5),(108140989558681,17),(140737471578113,3),(159008132938211,2),(649301712182209,13),(951088215727633,5),(1801439824104653,3),(8861085190774909,6),(22170214192500421,6),(148067197374074653,5),(276696631250953741,6),(556338525912325157,3),(2416923620660807201,3),(4611545283086450689,11),(7226904352843746841,11),(381364611866507317969,11),(9444732965601851473921,23),(579017791994999956106149,6),(604462909806215075725313,3),(123794003928545064364330189,6)]
  let base : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]
  let P:=rows.reverse.map Prod.fst ++ base
  have primes : ∀r∈P,r.Prime := prime_table rows base P (by decide +kernel) (by decide +kernel)
  let blocked (r : ℕ) :=
    let q:=(r+1)/2
    decide ((∃d∈([5,7,37,41]:List ℕ), 1<d ∧ d<q ∧ d∣q) ∨
      ∃z∈([(5,1),(6,65),(6,370253)]:List (ℕ×ℕ)),1+q=2^z.1*z.2)
  let ok (i : ℕ) :=
    let V:=2^(4*i+2)+1
    let F:=P.filter (fun r=>r∣V)
    decide (V∣F.prod^198 ∧ ∀r∈F,r%3=1 → r%64=61 →
      blocked r=true)
  have all : (List.range 50).all ok=true := by decide +kernel
  let i:=a/4
  have hi : i∈List.range 50 := List.mem_range.mpr (by dsimp [i]; omega)
  have idx : a=4*i+2 := by dsimp [i]; omega
  have v : p∣2^(4*i+2)+1 := by rwa [←idx,Nat.add_comm]
  have row:=of_decide_eq_true (List.all_eq_true.mp all i hi)
  obtain ⟨r,hr,div⟩:=(Prime.dvd_prod_iff pp.prime).mp (pp.dvd_of_dvd_pow (v.trans row.1))
  have eq: p=r := (Nat.prime_dvd_prime_iff_eq pp (primes r (List.mem_filter.mp hr).1)).mp div
  subst r
  obtain ⟨k,hk⟩:=shift
  have residue : p%64=61 := by omega
  have bad:=of_decide_eq_true (row.2 p hr res residue)
  rw [show (p+1)/2=q by omega] at bad
  rcases bad with ⟨d,_,one,lt,dv⟩|⟨z,mem,eq⟩
  · exact Nat.not_prime_of_dvd_of_lt dv one lt qp
  · have prop : ¬2∣z.2 ∧ ¬z.2.Prime := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨by decide,Nat.not_prime_one⟩
      · exact ⟨by decide,Nat.not_prime_of_dvd_of_lt (by decide : 5∣65) (by decide) (by decide)⟩
      · exact ⟨by decide,Nat.not_prime_of_dvd_of_lt (by decide : 13∣370253) (by decide) (by decide)⟩
    rw [eq,Nat.ordCompl_pow_mul_of_not_dvd z.1 Nat.prime_two prop.1] at child
    exact prop.2 child
end OMA.Direct198

namespace OMA.CapTable
open Finset
/-- Every odd squareful core through one million admitting the binary balance
has a binary exponent at most 198 in the residue class two modulo four. -/
theorem million {c a : ℕ} {S : Finset ℕ} (oc : Odd c) (sf : ∀p∈c.primeFactors,2≤c.factorization p)
    (bound : c≤1000000) (ar : a%4=2) (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q)) : a≤198 := by
  let l:=a/4
  have parity : Odd (2*l+1) := ⟨l,rfl⟩
  have seed : 5∣2^a+1 := by
    rw [show a=2*(2*l+1) by dsimp [l]; omega,pow_mul]
    simpa using parity.nat_add_dvd_pow_add_pow 4 1
  have mem:=bounded_table oc sf bound seed ord flat
  let cs : List ℕ := [225,1125,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,41503,50625,54675,54925,60025,64827,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025]
  have cover : ([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ).all (fun c=>decide (c∈cs ∨ c∈([2187,75625,25,625,1,27,81,121,243,32761] : List ℕ)))=true := by decide +kernel
  have result:=of_decide_eq_true (List.all_eq_true.mp cover c mem)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at result
  rcases result with m|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (OMA.MultiCensus.listed55 m ar ord flat).trans (by decide)
  · rw [show (∏p∈(2187:ℕ).primeFactors,(1+p^(2187:ℕ).factorization p))=2188 by decide +kernel] at flat
    exact OMA.GaussianCensus.core2187 ar ord flat
  · rw [show (∏p∈(75625:ℕ).primeFactors,(1+p^(75625:ℕ).factorization p))=76372 by decide +kernel] at flat
    exact OMA.GaussianCensus.core75625 ar ord flat
  · rw [show (∏p∈(25:ℕ).primeFactors,(1+p^(25:ℕ).factorization p))=26 by decide +kernel] at flat
    exact OMA.GaussianCensus.core25 ar ord flat
  · rw [show (∏p∈(625:ℕ).primeFactors,(1+p^(625:ℕ).factorization p))=626 by decide +kernel] at flat
    exact OMA.GaussianCensus.core625 ar ord flat
  · have h:=OMA.MultiCensus.core1 ar ord flat
    omega
  · have h:=OMA.MultiCensus.core27 ar ord flat
    omega
  · have h:=OMA.MultiCensus.core81 ar ord flat
    omega
  · have h:=OMA.MultiCensus.core121 ar ord flat
    omega
  · have h:=OMA.MultiCensus.core243 ar ord flat
    omega
  · have h:=OMA.MultiCensus.core32761 ar ord flat
    omega
end OMA.CapTable

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R2

/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

/-- Remaining direct seeds for large cores divisible by three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    1000000<c → 3∣c →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)).card ≤ K

/-- Remaining direct seeds for large cores coprime to three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    1000000<c → ¬3∣c →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 c oc sf
  by_cases small : c≤1000000
  · refine ⟨0,?_⟩
    intro a S b u ha _ box ordinary balance
    by_cases ar : a%4=2
    · have pr (q) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c := by
        refine ⟨(ordinary q h).1, ?_, fun d=>(ordinary q h).2 (d.mul_left _)⟩
        have := (Finset.mem_Icc.mp (box h)).1
        omega
      have flat : (2^a+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=
          2^(a+1)*c*(∏q∈S,q) := by
        change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
          2*(2^a*c)*(∏q∈S,q) at balance
        rw [split_core (a:=a) (by omega) oc] at balance
        simpa only [pow_succ,Nat.add_comm 1,mul_assoc,mul_left_comm,mul_comm] using balance
      have lim:=OMA.CapTable.million oc sf small ar pr flat
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro p ps
      rintro ⟨hm,dv,pm,q,qs,ts,shift,_,edge⟩
      exact OMA.Direct198.impossible lim hm (ordinary p ps).1 dv pm (ordinary q qs).1 (ordinary _ ts).1 shift edge
    · simp [ar]
  · by_cases three : 3∣c
    · exact h1 c oc sf (by omega) three
    · exact h2 c oc sf (by omega) three

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R2
