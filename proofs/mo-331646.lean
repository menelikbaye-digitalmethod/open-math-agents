import OMAStatements.S_mo_331646

-- Problem: mo-331646. Does every infinite minimal subshift contain k distinct pairwise
-- asymptotic points for every k?
--
-- No. Counterexample: the period-doubling Toeplitz subshift X over {0,1}: x is in X iff for
-- every level k there is a phase r such that x_n = v_2(n + r) mod 2 whenever v_2(n + r) < k.
-- X is closed, shift-invariant, infinite, and minimal (each window of any point is matched by
-- some forward shift of any other point). If x, y in X agree from some N on, their phases agree
-- modulo 2^k at level k + 1, so x and y can only differ at positions n with 2^k | n + r for all
-- k; hence two asymptotic points of X differ in at most one coordinate. Over a 2-letter alphabet
-- this rules out three distinct pairwise asymptotic points, so the claim fails for k = 3.

namespace MO331646

open Filter Topology Uniformity OMA.S_mo_331646

/-- `a` has 2-adic valuation exactly `j`. -/
def D (a : ℤ) (j : ℕ) : Prop := (2:ℤ) ^ j ∣ a ∧ ¬ (2:ℤ) ^ (j + 1) ∣ a

lemma D_congr {a b : ℤ} {j : ℕ} (h : (2:ℤ) ^ (j + 1) ∣ a - b) : D a j → D b j := by
  rintro ⟨h1, h2⟩
  have h' : (2:ℤ) ^ j ∣ a - b := (pow_dvd_pow 2 (Nat.le_succ j)).trans h
  refine ⟨?_, ?_⟩
  · have := dvd_sub h1 h'
    simpa using this
  · intro h3
    apply h2
    have := dvd_add h3 h
    simpa using this

lemma exists_D {a : ℤ} {k : ℕ} (h : ¬ (2:ℤ) ^ k ∣ a) : ∃ j < k, D a j := by
  have hex : ∃ j, ¬ (2:ℤ) ^ (j + 1) ∣ a := by
    rcases k with _ | k
    · simp at h
    · exact ⟨k, h⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hc
    push Not at hc
    apply h
    have := Nat.find_min' hex (show ¬ (2:ℤ) ^ (Nat.find hex + 1) ∣ a from Nat.find_spec hex)
    by_contra h'
    rcases k with _ | k
    · simp at h'
    · exact absurd (Nat.find_min hex (show k < Nat.find hex by omega)) (by simpa using h')
  · rcases hj : Nat.find hex with _ | j
    · simp
    · have := Nat.find_min hex (show j < Nat.find hex by omega)
      push Not at this
      exact this

/-- `x` follows the period-doubling Toeplitz skeleton at level `k` with phase `r`. -/
def cond (k : ℕ) (r : ℤ) (x : ℤ → Fin 2) : Prop :=
  ∀ n : ℤ, ∀ j : ℕ, j < k → D (n + r) j → (x n).val = j % 2

lemma cond_congr {k : ℕ} {r r' : ℤ} {x : ℤ → Fin 2} (h : (2:ℤ) ^ k ∣ r - r') :
    cond k r x → cond k r' x := by
  intro hc n j hj hD
  apply hc n j hj
  apply D_congr _ hD
  have : (2:ℤ) ^ (j + 1) ∣ 2 ^ k := pow_dvd_pow 2 hj
  have e : (n + r') - (n + r) = -(r - r') := by ring
  rw [e]
  exact dvd_neg.mpr (this.trans h)

lemma iter_shift {A : Type} (y : ℤ → A) (t : ℕ) (n : ℤ) : (shift^[t] y) n = y (n + t) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [shift]
    rw [ih]
    push_cast
    ring_nf


/-- The Toeplitz subshift (period doubling). -/
def X : Set (ℤ → Fin 2) := {x | ∀ k : ℕ, ∃ r : Fin (2 ^ k), cond k ((r : ℕ) : ℤ) x}

lemma mem_X_of {x : ℤ → Fin 2} (h : ∀ k : ℕ, ∃ r : ℤ, cond k r x) : x ∈ X := by
  intro k
  obtain ⟨r, hr⟩ := h k
  have hpos : (0:ℤ) < 2 ^ k := by positivity
  have h0 : 0 ≤ r % 2 ^ k := Int.emod_nonneg _ hpos.ne'
  have h1 : r % 2 ^ k < 2 ^ k := Int.emod_lt_of_pos _ hpos
  refine ⟨⟨(r % 2 ^ k).toNat, ?_⟩, ?_⟩
  · have : ((r % 2 ^ k).toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
    exact_mod_cast this
  · simp only
    rw [Int.toNat_of_nonneg h0]
    apply cond_congr _ hr
    refine ⟨r / 2 ^ k, ?_⟩
    have := Int.mul_ediv_add_emod r (2 ^ k)
    linarith

lemma isClosed_cond (k : ℕ) (r : ℤ) : IsClosed {x : ℤ → Fin 2 | cond k r x} := by
  have : {x : ℤ → Fin 2 | cond k r x} =
      ⋂ n : ℤ, ⋂ j : ℕ, {x | j < k → D (n + r) j → (x n).val = j % 2} := by
    ext x; simp [cond]
  rw [this]
  refine isClosed_iInter fun n => isClosed_iInter fun j => ?_
  by_cases hP : j < k ∧ D (n + r) j
  · have : {x : ℤ → Fin 2 | j < k → D (n + r) j → (x n).val = j % 2} =
        (fun x : ℤ → Fin 2 => x n) ⁻¹' {a : Fin 2 | a.val = j % 2} := by
      ext x; simp [hP.1, hP.2]
    rw [this]
    exact IsClosed.preimage (continuous_apply n) (isClosed_discrete _)
  · have : {x : ℤ → Fin 2 | j < k → D (n + r) j → (x n).val = j % 2} = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ hP
    rw [this]; exact isClosed_univ

lemma isClosed_X : IsClosed X := by
  have : X = ⋂ k : ℕ, ⋃ r : Fin (2 ^ k), {x : ℤ → Fin 2 | cond k ((r : ℕ) : ℤ) x} := by
    ext x; simp [X]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iUnion_of_finite fun r => isClosed_cond k _

lemma pv_of_D {a : ℤ} {j : ℕ} (h : D a j) : padicValInt 2 a = j := by
  have e1 := (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) j a).mp (by exact_mod_cast h.1)
  have e2 := mt (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) (j + 1) a).mpr
    (by exact_mod_cast h.2)
  push Not at e2
  omega

/-- The Toeplitz point with phase `r` (hole filled with `0`). -/
def p (r : ℤ) : ℤ → Fin 2 := fun n => ⟨padicValInt 2 (n + r) % 2, Nat.mod_lt _ (by norm_num)⟩

lemma p_mem (r : ℤ) : p r ∈ X := by
  apply mem_X_of
  intro k
  refine ⟨r, ?_⟩
  intro n j _ hD
  simp [p, pv_of_D hD]

lemma p_inj : Function.Injective (fun r : ℕ => p (r : ℤ)) := by
  intro r s hrs
  by_contra hne
  have hd : ((s : ℤ) - r) ≠ 0 := by omega
  have hc := congrFun hrs ((s : ℤ) - r - r)
  simp only [p, Fin.mk.injEq] at hc
  have e1 : (s : ℤ) - r - r + r = (s - r) := by ring
  have e2 : (s : ℤ) - r - r + s = 2 * (s - r) := by ring
  rw [e1, e2] at hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h22 : padicValInt 2 (2 : ℤ) = 1 := padicValInt.self (p := 2) (by norm_num)
  rw [padicValInt.mul (by norm_num) hd, h22] at hc
  omega

lemma X_infinite : X.Infinite := Set.infinite_of_injective_forall_mem p_inj (fun _ => p_mem _)

lemma shift_mem {x : ℤ → Fin 2} (hx : x ∈ X) : shift x ∈ X := by
  apply mem_X_of
  intro k
  obtain ⟨r, hr⟩ := hx k
  refine ⟨(r : ℕ) + 1, ?_⟩
  intro n j hj hD
  apply hr (n + 1) j hj
  have e : n + (((r : ℕ) : ℤ) + 1) = n + 1 + ((r : ℕ) : ℤ) := by ring
  rwa [e] at hD

lemma unshift_mem {x : ℤ → Fin 2} (hx : x ∈ X) : (fun n => x (n - 1)) ∈ X := by
  apply mem_X_of
  intro k
  obtain ⟨r, hr⟩ := hx k
  refine ⟨(r : ℕ) - 1, ?_⟩
  intro n j hj hD
  apply hr (n - 1) j hj
  have e : n + (((r : ℕ) : ℤ) - 1) = n - 1 + ((r : ℕ) : ℤ) := by ring
  rwa [e] at hD

lemma shift_image : shift '' X = X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact shift_mem hy
  · intro hx
    refine ⟨_, unshift_mem hx, ?_⟩
    funext n; simp [shift]


lemma D_odd (e T : ℕ) : D ((2:ℤ) ^ e * (2 * T + 1)) e := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, Int.mul_dvd_mul_iff_left (by positivity)]
  omega

lemma approx {x y : ℤ → Fin 2} (hx : x ∈ X) (hy : y ∈ X) (I : Finset ℤ) :
    ∃ t : ℕ, ∀ n ∈ I, y (n + t) = x n := by
  set K := 2 * (I.sup Int.natAbs) + 1 with hK
  have hsep : ∀ n1 ∈ I, ∀ n2 ∈ I, (2:ℤ) ^ K ∣ n1 - n2 → n1 = n2 := by
    intro n1 h1 n2 h2 hd
    have hle1 := Finset.le_sup (f := Int.natAbs) h1
    have hle2 := Finset.le_sup (f := Int.natAbs) h2
    have hab := Int.natAbs_sub_le n1 n2
    have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_pow]; simp only [Int.reduceAbs]; omega)
    omega
  obtain ⟨r, hr⟩ := hx K
  obtain ⟨s, hs⟩ := hy (K + 2)
  set R : ℤ := ((r : ℕ) : ℤ)
  set S : ℤ := ((s : ℕ) : ℤ)
  suffices H : ∃ t : ℕ, (2:ℤ) ^ K ∣ (t + S) - R ∧
      ∀ n0 ∈ I, (2:ℤ) ^ K ∣ n0 + R → y (n0 + t) = x n0 by
    obtain ⟨t, ht1, ht2⟩ := H
    refine ⟨t, fun n hn => ?_⟩
    by_cases h : (2:ℤ) ^ K ∣ n + R
    · exact ht2 n hn h
    · obtain ⟨j, hj, hD⟩ := exists_D h
      apply Fin.ext
      rw [hr n j hj hD]
      apply hs (n + t) j (by omega)
      apply D_congr _ hD
      have : (2:ℤ) ^ (j + 1) ∣ 2 ^ K := pow_dvd_pow 2 hj
      have e : n + R - (n + t + S) = -((t + S) - R) := by ring
      rw [e]
      exact dvd_neg.mpr (this.trans ht1)
  by_cases hex : ∃ n0 ∈ I, (2:ℤ) ^ K ∣ n0 + R
  · obtain ⟨n0, hn0, hdiv⟩ := hex
    set c := (x n0).val with hc
    have hc2 : c < 2 := (x n0).isLt
    obtain ⟨e, hce, hKe, heK⟩ : ∃ e : ℕ, c = e % 2 ∧ K ≤ e ∧ e < K + 2 := by
      by_cases h : c = K % 2
      · exact ⟨K, h, le_refl _, by omega⟩
      · exact ⟨K + 1, by omega, by omega, by omega⟩
    set T : ℕ := n0.natAbs + S.natAbs
    have hpe : (1:ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have hT : (0:ℤ) ≤ 2 ^ e * (2 * T + 1) - n0 - S := by
      have : (2 * T + 1 : ℤ) ≤ 2 ^ e * (2 * T + 1) := by nlinarith
      push_cast [T] at this ⊢
      linarith [le_abs_self n0, le_abs_self S, abs_nonneg n0, abs_nonneg S]
    refine ⟨(2 ^ e * (2 * T + 1) - n0 - S).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hT]
      have e1 : 2 ^ e * (2 * (T:ℤ) + 1) - n0 - S + S - R = 2 ^ e * (2 * T + 1) - (n0 + R) := by
        ring
      rw [e1]
      exact dvd_sub ((pow_dvd_pow 2 hKe).trans (dvd_mul_right _ _)) hdiv
    · intro n1 hn1 hdiv1
      have : n1 = n0 := hsep n1 hn1 n0 hn0 (by
        have e1 : n1 - n0 = (n1 + R) - (n0 + R) := by ring
        rw [e1]; exact dvd_sub hdiv1 hdiv)
      subst this
      apply Fin.ext
      rw [← hc, hce]
      apply hs _ e heK
      rw [Int.toNat_of_nonneg hT]
      have e1 : n1 + (2 ^ e * (2 * (T:ℤ) + 1) - n1 - S) + S = 2 ^ e * (2 * T + 1) := by ring
      rw [e1]
      exact_mod_cast D_odd e T
  · push Not at hex
    set T : ℕ := R.natAbs + S.natAbs
    have hpe : (1:ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hT : (0:ℤ) ≤ 2 ^ K * T + R - S := by
      have h0 : (0:ℤ) ≤ T := by positivity
      have : (T : ℤ) ≤ 2 ^ K * T := by nlinarith
      push_cast [T] at this ⊢
      linarith [neg_le_abs R, le_abs_self S]
    refine ⟨(2 ^ K * T + R - S).toNat, ?_, fun n0 hn0 hd => absurd hd (hex n0 hn0)⟩
    rw [Int.toNat_of_nonneg hT]
    have e1 : 2 ^ K * (T:ℤ) + R - S + S - R = 2 ^ K * T := by ring
    rw [e1]
    exact dvd_mul_right _ _

lemma minimal (Y : Set (ℤ → Fin 2)) (hYX : Y ⊆ X) (hne : Y.Nonempty) (hcl : IsClosed Y)
    (hinv : Set.MapsTo shift Y Y) : Y = X := by
  refine Set.Subset.antisymm hYX fun x hx => ?_
  rw [← hcl.closure_eq, mem_closure_iff]
  intro o ho hxo
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ho x hxo
  obtain ⟨y, hy⟩ := hne
  obtain ⟨t, ht⟩ := approx hx (hYX hy) I
  refine ⟨shift^[t] y, hsub ?_, hinv.iterate t hy⟩
  intro a ha
  rw [iter_shift, ht a ha]
  exact (hu a ha).2


lemma asym_eventually {x y : ℤ → Fin 2} (h : Asymptotic x y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n = y n := by
  letI : UniformSpace (Fin 2) := ⊥
  have hV : {q : (ℤ → Fin 2) × (ℤ → Fin 2) | q.1 0 = q.2 0} ∈ 𝓤 (ℤ → Fin 2) := by
    rw [Pi.uniformity]
    refine Filter.mem_iInf_of_mem 0 ?_
    refine ⟨SetRel.id, ?_, ?_⟩
    · show SetRel.id ∈ 𝓤[(⊥ : UniformSpace (Fin 2))]
      rw [bot_uniformity]; exact Filter.mem_principal_self _
    · intro q hq
      exact hq
  have := (h hV)
  rw [Filter.mem_map, Filter.mem_atTop_sets] at this
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  have e : (shift^[n] x) 0 = (shift^[n] y) 0 := this
  rw [iter_shift, iter_shift, zero_add] at e
  exact e

lemma phase_dvd {x y : ℤ → Fin 2} {N : ℤ} (hagree : ∀ n : ℤ, N ≤ n → x n = y n)
    (k : ℕ) {R S : ℤ} (hr : cond (k + 1) R x) (hs : cond (k + 1) S y) :
    (2:ℤ) ^ k ∣ S - R := by
  have key : ∀ j, j ≤ k → (2:ℤ) ^ j ∣ S - R := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      have hj := ih (by omega)
      by_contra hnd
      set T : ℕ := N.natAbs + S.natAbs
      have hpe : (1:ℤ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      set n : ℤ := 2 ^ (j + 1) * (2 * T + 1) - S
      have hnN : N ≤ n := by
        have : (2 * T + 1 : ℤ) ≤ 2 ^ (j + 1) * (2 * T + 1) := by nlinarith
        push_cast [T, n] at this ⊢
        linarith [le_abs_self N, le_abs_self S, abs_nonneg N, abs_nonneg S]
      have hDy : D (n + S) (j + 1) := by
        have e : n + S = 2 ^ (j + 1) * (2 * (T : ℤ) + 1) := by simp [n]
        rw [e]; exact_mod_cast D_odd (j + 1) T
      have hDx : D (n + R) j := by
        refine ⟨?_, ?_⟩
        · have e : n + R = (n + S) - (S - R) := by ring
          rw [e]
          exact dvd_sub ((pow_dvd_pow 2 (Nat.le_succ j)).trans hDy.1) hj
        · intro hc
          apply hnd
          have e : S - R = (n + S) - (n + R) := by ring
          rw [e]
          exact dvd_sub hDy.1 hc
      have h1 := hr n j (by omega) hDx
      have h2 := hs n (j + 1) (by omega) hDy
      rw [hagree n hnN] at h1
      omega
  exact key k le_rfl

lemma diff_dvd {x y : ℤ → Fin 2} (hy : y ∈ X) {N : ℤ} (hagree : ∀ n : ℤ, N ≤ n → x n = y n)
    (k : ℕ) {R : ℤ} (hr : cond (k + 1) R x) (n : ℤ) (hn : x n ≠ y n) :
    (2:ℤ) ^ k ∣ n + R := by
  obtain ⟨s, hs⟩ := hy (k + 1)
  have hd := phase_dvd hagree k hr hs
  by_contra hc
  obtain ⟨j, hj, hD⟩ := exists_D hc
  apply hn
  apply Fin.ext
  rw [hr n j (by omega) hD]
  symm
  apply hs n j (by omega)
  apply D_congr _ hD
  have e : n + R - (n + ((s : ℕ) : ℤ)) = -(((s : ℕ) : ℤ) - R) := by ring
  rw [e]
  exact dvd_neg.mpr ((pow_dvd_pow 2 hj).trans hd)

lemma uniq {x y : ℤ → Fin 2} (hx : x ∈ X) (hy : y ∈ X) (h : Asymptotic x y)
    (n1 n2 : ℤ) (h1 : x n1 ≠ y n1) (h2 : x n2 ≠ y n2) : n1 = n2 := by
  obtain ⟨N, hN⟩ := asym_eventually h
  have hagree : ∀ n : ℤ, (N : ℤ) ≤ n → x n = y n := by
    intro n hn
    have := hN n.toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  set k := (n1 - n2).natAbs
  obtain ⟨r, hr⟩ := hx (k + 1)
  have d1 := diff_dvd hy hagree k hr n1 h1
  have d2 := diff_dvd hy hagree k hr n2 h2
  have hd : (2:ℤ) ^ k ∣ n1 - n2 := by
    have e : n1 - n2 = (n1 + ((r : ℕ) : ℤ)) - (n2 + ((r : ℕ) : ℤ)) := by ring
    rw [e]; exact dvd_sub d1 d2
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_pow]; simp only [Int.reduceAbs]; omega)
  omega

end MO331646

open MO331646 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331646.main) := by
  intro h
  obtain ⟨f, hinj, hmem, hasym⟩ := h 2 X ⟨⟨isClosed_X, shift_image⟩, ⟨p 0, p_mem 0⟩, minimal⟩
    X_infinite 3 (by norm_num)
  have fin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
  have hab : f 0 ≠ f 1 := fun e => absurd (hinj e) (by decide)
  have hac : f 0 ≠ f 2 := fun e => absurd (hinj e) (by decide)
  have hbc : f 1 ≠ f 2 := fun e => absurd (hinj e) (by decide)
  obtain ⟨n1, hn1⟩ := Function.ne_iff.mp hab
  obtain ⟨n2, hn2⟩ := Function.ne_iff.mp hac
  have U01 := uniq (hmem 0) (hmem 1) (hasym 0 1)
  have U02 := uniq (hmem 0) (hmem 2) (hasym 0 2)
  have U12 := uniq (hmem 1) (hmem 2) (hasym 1 2)
  by_cases h12 : n1 = n2
  · subst h12
    apply hbc
    funext n
    by_cases hn : n = n1
    · subst hn; exact fin2 _ _ _ hn1 hn2
    · have e1 : f 0 n = f 1 n := by
        by_contra hc; exact hn (U01 n n1 hc hn1)
      have e2 : f 0 n = f 2 n := by
        by_contra hc; exact hn (U02 n n1 hc hn2)
      rw [← e1, ← e2]
  · have e1 : f 0 n1 = f 2 n1 := by
      by_contra hc; exact h12 (U02 n1 n2 hc hn2)
    have e2 : f 0 n2 = f 1 n2 := by
      by_contra hc; exact h12 (U01 n1 n2 hn1 hc)
    apply h12
    apply U12 n1 n2
    · rw [← e1]; exact fun e => hn1 e.symm
    · rw [← e2]; exact hn2
