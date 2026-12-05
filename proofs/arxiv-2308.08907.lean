import OMAStatements.S_arxiv_2308_08907

open Polynomial

private theorem degree_eval_large {K : Type*} [Field K]
    (f : Polynomial (Polynomial K)) (hf : f ≠ 0) (b : Polynomial K) (hb : b ≠ 0)
    (hn : 0 < f.natDegree)
    (h : ∀ i < f.natDegree, (f.coeff i).natDegree < b.natDegree) :
    f.natDegree * b.natDegree ≤ (f.eval b).natDegree := by
  let n := f.natDegree
  let g (i : ℕ) := f.coeff i * b ^ i
  have hlead : (g n).natDegree = (f.coeff n).natDegree + n * b.natDegree := by
    dsimp [g]
    rw [natDegree_mul (by simpa [n, coeff_natDegree] using leadingCoeff_ne_zero.mpr hf)
      (pow_ne_zero _ hb), natDegree_pow]
  have hlow (i : ℕ) (hi : i ∈ Finset.range n) : (g i).natDegree < n * b.natDegree := by
    have hin : i < n := Finset.mem_range.mp hi
    calc
      (g i).natDegree ≤ (f.coeff i).natDegree + i * b.natDegree := by
        simpa [g, natDegree_pow] using (natDegree_mul_le (p := f.coeff i) (q := b ^ i))
      _ < b.natDegree + i * b.natDegree := Nat.add_lt_add_right (h i hin) _
      _ ≤ n * b.natDegree := by
        rw [add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  have hs : (∑ i ∈ Finset.range n, g i).natDegree < (g n).natDegree := by
    have hpos : 0 < b.natDegree := (Nat.zero_le _).trans_lt (h 0 hn)
    have hmul : 0 < n * b.natDegree := Nat.mul_pos hn hpos
    have hsum : (∑ i ∈ Finset.range n, g i).natDegree ≤ n * b.natDegree - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun i hi => by have := hlow i hi; omega
    omega
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  change n * b.natDegree ≤ ((∑ i ∈ Finset.range n, g i) + g n).natDegree
  rw [natDegree_add_eq_right_of_natDegree_lt hs, hlead]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08907.main := by
  intro K _ f hf
  classical
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  by_contra! hfinite
  let S := hfinite.toFinset
  have hS (p : Polynomial K) : p ∈ S ↔ p.Monic ∧ Irreducible p ∧ ∃ a, p ∣ f.eval a :=
    hfinite.mem_toFinset
  let P : Polynomial K := ∏ p ∈ S, p
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => ((hS p).mp hp).2.1.ne_zero
  have hinf : (f.natDegree : Cardinal) < Cardinal.mk (Polynomial K) :=
    (Cardinal.natCast_lt_aleph0).trans_le (Cardinal.aleph0_le_mk _)
  obtain ⟨a, ha⟩ := f.exists_eval_ne_zero_of_natDegree_lt_card hf0 hinf
  let c := f.eval a
  let B := ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natDegree
  let N := a.natDegree + c.natDegree + B + 1
  let b := a + c * P * (X : Polynomial K) ^ N
  have hbig : (c * P * (X : Polynomial K) ^ N).natDegree =
      c.natDegree + P.natDegree + N := by
    rw [natDegree_mul (mul_ne_zero ha hP) (pow_ne_zero _ X_ne_zero),
      natDegree_mul ha hP, natDegree_X_pow]
  have hbd : b.natDegree = c.natDegree + P.natDegree + N := by
    change (a + c * P * (X : Polynomial K) ^ N).natDegree = _
    rw [natDegree_add_eq_right_of_natDegree_lt, hbig]
    rw [hbig]
    dsimp [N]
    omega
  have hb : b ≠ 0 := by
    intro h
    have : b.natDegree = 0 := by simp [h]
    dsimp [N] at hbd
    omega
  have hcoeff (i : ℕ) (hi : i < f.natDegree) : (f.coeff i).natDegree < b.natDegree := by
    have hs : (f.coeff i).natDegree ≤ B := Finset.single_le_sum
      (fun j _ => Nat.zero_le (f.coeff j).natDegree) (Finset.mem_range.mpr hi)
    dsimp [N] at hbd
    omega
  have hlarge := degree_eval_large f hf0 b hb hf hcoeff
  have hgt : c.natDegree < (f.eval b).natDegree := by
    have hmul : b.natDegree ≤ f.natDegree * b.natDegree := by
      simpa using Nat.mul_le_mul_right b.natDegree (show 1 ≤ f.natDegree by omega)
    dsimp [N] at hbd
    omega
  have hdvd : c * P ∣ f.eval b - c := by
    apply dvd_trans _ (sub_dvd_eval_sub b a f)
    exact ⟨X ^ N, by dsimp [b]; ring⟩
  obtain ⟨k, hk⟩ := hdvd
  let q := 1 + P * k
  have hq : f.eval b = c * q := by dsimp [q]; linear_combination hk
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
    rw [hq, natDegree_zero] at hgt
    omega
  have hqU : ¬IsUnit q := by
    intro hu
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [hq, natDegree_mul ha hq0, hd, add_zero] at hgt
    exact (lt_irrefl _ hgt)
  obtain ⟨r, hr, hrq⟩ := WfDvdMonoid.exists_irreducible_factor hqU hq0
  let p := normalize r
  have hp : Irreducible p := (associated_normalize r).irreducible_iff.mp hr
  have hpq : p ∣ q := normalize_dvd_iff.mpr hrq
  have hpS : p ∈ S :=
    (hS p).mpr ⟨monic_normalize hr.ne_zero, hp, b, hq.symm ▸ dvd_mul_of_dvd_right hpq c⟩
  have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpS
  have hone : p ∣ 1 := by
    have hz := dvd_sub hpq (dvd_mul_of_dvd_left hpP k)
    simpa [q] using hz
  exact hp.not_isUnit (isUnit_of_dvd_one hone)
