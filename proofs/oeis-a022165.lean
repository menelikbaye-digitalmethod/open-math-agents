import OMAStatements.S_oeis_a022165
import Mathlib

namespace OMA.S_oeis_a022165

open Real

noncomputable def al : ℝ := 3 + Real.sqrt 5

lemma sqrt5_bounds : 2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma al_sq : al ^ 2 = 6 * al - 4 := by
  unfold al; nlinarith [sq5]

lemma al_bounds : 5 < al ∧ al < 6 := by
  unfold al; obtain ⟨h1, h2⟩ := sqrt5_bounds; constructor <;> linarith

lemma h_eq : h = al - 4 := by
  unfold h al; ring

lemma irr5 : Irrational (Real.sqrt 5) := by
  have : Nat.Prime 5 := by norm_num
  exact_mod_cast this.irrational_sqrt

lemma irr_mul (x : ℕ) (hx : 0 < x) (y : ℤ) : (x : ℝ) * al ≠ (y : ℝ) := by
  intro hy
  have hirr : Irrational ((x : ℝ) * Real.sqrt 5) := by
    have := irr5.natCast_mul hx.ne'
    exact this
  apply hirr
  refine ⟨((y : ℚ) - 3 * x), ?_⟩
  push_cast
  unfold al at hy
  linarith

lemma floor_step (x : ℕ) (hx : 0 < x) :
    ((⌊(x : ℝ) * al⌋₊ : ℕ) : ℝ) < (x : ℝ) * al ∧ (x : ℝ) * al < ((⌊(x : ℝ) * al⌋₊ : ℕ) : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (x : ℝ) * al := by
    have := al_bounds.1; positivity
  refine ⟨?_, Nat.lt_floor_add_one _⟩
  refine lt_of_le_of_ne (Nat.floor_le h0) ?_
  intro h
  exact irr_mul x hx (⌊(x : ℝ) * al⌋₊ : ℤ) (by rw [← h]; simp)

lemma step2 (x : ℕ) (hx : 0 < x) :
    ((⌊((⌊(x : ℝ) * al⌋₊ : ℕ) : ℝ) * al⌋₊ : ℕ) : ℤ) = 6 * ((⌊(x : ℝ) * al⌋₊ : ℕ) : ℤ) - 4 * (x : ℤ) := by
  obtain ⟨h1, h2⟩ := floor_step x hx
  set x' := ⌊(x : ℝ) * al⌋₊ with hx'
  obtain ⟨b1, b2⟩ := al_bounds
  have key : (x' : ℝ) * al - (6 * (x' : ℝ) - 4 * (x : ℝ)) = ((x : ℝ) * al - x') * (6 - al) := by
    linear_combination ((x : ℝ)) * al_sq
  have hpos : 0 < (x' : ℝ) * al - (6 * (x' : ℝ) - 4 * (x : ℝ)) := by
    rw [key]; apply mul_pos <;> linarith
  have hlt : (x' : ℝ) * al - (6 * (x' : ℝ) - 4 * (x : ℝ)) < 1 := by
    rw [key]
    have : 0 < 6 - al := by linarith
    have h3 : (x : ℝ) * al - x' < 1 := by linarith
    nlinarith
  have h0 : (0 : ℝ) ≤ (x' : ℝ) * al := by positivity
  rw [Int.natCast_floor_eq_floor h0]
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma A_step (x : ℕ) (hx : 0 < x) :
    ((⌊(x : ℝ) * h⌋₊ : ℕ) : ℤ) = ((⌊(x : ℝ) * al⌋₊ : ℕ) : ℤ) - 4 * (x : ℤ) := by
  obtain ⟨b1, b2⟩ := al_bounds
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ (x : ℝ) * h := by
    rw [h_eq]; apply mul_nonneg hx0.le; linarith
  have h1 : (0 : ℝ) ≤ (x : ℝ) * al := by positivity
  rw [Int.natCast_floor_eq_floor h0, Int.natCast_floor_eq_floor h1, h_eq]
  have : (x : ℝ) * (al - 4) = (x : ℝ) * al + ((-4 * (x : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [this, Int.floor_add_intCast]
  ring

lemma irr_h : Irrational h := by
  unfold h
  have := irr5.sub_natCast 1
  simpa using this

lemma hconj : h.HolderConjugate al := by
  rw [Real.holderConjugate_iff]
  obtain ⟨b1, b2⟩ := al_bounds
  refine ⟨?_, ?_⟩
  · rw [h_eq]; linarith
  · rw [h_eq]
    unfold al
    obtain ⟨c1, c2⟩ := sqrt5_bounds
    have e1 : Real.sqrt 5 - 1 ≠ 0 := by linarith
    have e2 : 3 + Real.sqrt 5 ≠ 0 := by linarith
    have e3 : 3 + Real.sqrt 5 - 4 ≠ 0 := by linarith
    field_simp
    nlinarith [sq5]

lemma comp (m : ℕ) (hm : 1 ≤ m) :
    (∀ k : ℕ, 1 ≤ k → beattyA k ≠ m) ↔ ∃ j : ℕ, 1 ≤ j ∧ ⌊(j : ℝ) * al⌋₊ = m := by
  have hR := Irrational.beattySeq_symmDiff_beattySeq_pos hconj irr_h
  have hm' : (m : ℤ) ∈ {n : ℤ | 0 < n} := by simp; omega
  rw [← hR] at hm'
  obtain ⟨b1, b2⟩ := al_bounds
  have hhpos : 0 < h := by rw [h_eq]; linarith
  have hA : ∀ k : ℕ, ((beattyA k : ℕ) : ℤ) = beattySeq h (k : ℤ) := by
    intro k
    unfold beattyA beattySeq
    rw [Int.natCast_floor_eq_floor (by positivity)]
    simp
  have hB : ∀ k : ℕ, ((⌊(k : ℝ) * al⌋₊ : ℕ) : ℤ) = beattySeq al (k : ℤ) := by
    intro k
    unfold beattySeq
    rw [Int.natCast_floor_eq_floor (by positivity)]
    simp
  have inA : (m : ℤ) ∈ {beattySeq h k | k > 0} ↔ ∃ k : ℕ, 1 ≤ k ∧ beattyA k = m := by
    constructor
    · rintro ⟨k, hk, hkm⟩
      lift k to ℕ using hk.le
      refine ⟨k, by omega, ?_⟩
      have := hA k
      omega
    · rintro ⟨k, hk, hkm⟩
      refine ⟨(k : ℤ), by omega, ?_⟩
      rw [← hA k, hkm]
  have inB : (m : ℤ) ∈ {beattySeq al k | k > 0} ↔ ∃ k : ℕ, 1 ≤ k ∧ ⌊(k : ℝ) * al⌋₊ = m := by
    constructor
    · rintro ⟨k, hk, hkm⟩
      lift k to ℕ using hk.le
      refine ⟨k, by omega, ?_⟩
      have := hB k
      omega
    · rintro ⟨k, hk, hkm⟩
      refine ⟨(k : ℤ), by omega, ?_⟩
      rw [← hB k, hkm]
  rw [← inB]
  have hx := Set.mem_symmDiff.mp hm'
  constructor
  · intro h1
    rcases hx with ⟨_, h3⟩ | ⟨h2, _⟩
    · exfalso
      obtain ⟨k, hk, hkm⟩ := inA.mp ‹_›
      exact h1 k hk hkm
    · exact h2
  · intro h2 k hk hkm
    rcases hx with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact h3 h2
    · exact h3 (inA.mpr ⟨k, hk, hkm⟩)

lemma fmono : StrictMono (fun j : ℕ => ⌊((j + 1 : ℕ) : ℝ) * al⌋₊) := by
  obtain ⟨b1, b2⟩ := al_bounds
  apply strictMono_nat_of_lt_succ
  intro j
  show ⌊((j + 1 : ℕ) : ℝ) * al⌋₊ < ⌊((j + 1 + 1 : ℕ) : ℝ) * al⌋₊
  have h0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * al := by positivity
  have : ⌊((j + 1 : ℕ) : ℝ) * al + 1⌋₊ = ⌊((j + 1 : ℕ) : ℝ) * al⌋₊ + 1 := Nat.floor_add_one h0
  have h2 : ((j + 1 : ℕ) : ℝ) * al + 1 ≤ ((j + 1 + 1 : ℕ) : ℝ) * al := by
    push_cast; nlinarith
  have := Nat.floor_mono h2
  omega

lemma fge (j : ℕ) : 1 ≤ ⌊((j + 1 : ℕ) : ℝ) * al⌋₊ := by
  obtain ⟨b1, b2⟩ := al_bounds
  apply Nat.le_floor
  push_cast
  have : (0 : ℝ) ≤ j := by positivity
  nlinarith

lemma B_formula (n : ℕ) (hn : 1 ≤ n) : beattyB n = ⌊(n : ℝ) * al⌋₊ := by
  set p : ℕ → Prop := fun m : ℕ => 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ m with hp
  set f : ℕ → ℕ := fun j => ⌊((j + 1 : ℕ) : ℝ) * al⌋₊ with hf
  have hpf : ∀ j, p (f j) := by
    intro j
    refine ⟨fge j, ?_⟩
    rw [comp _ (fge j)]
    exact ⟨j + 1, by omega, rfl⟩
  have hinf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_injective_forall_mem fmono.injective
    intro j; exact hpf j
  have hfin : ∀ hf : Set.Finite (Set.ofPred p), False := fun hf => hinf hf
  have hsurj : Set.SurjOn f { n : ℕ | ∀ hf : Set.Finite (Set.ofPred p), n < hf.toFinset.card }
      (Set.ofPred p) := by
    intro m hm
    have hm' : p m := hm
    obtain ⟨j, hj, hjm⟩ := (comp m hm'.1).mp hm'.2
    refine ⟨j - 1, fun hf => (hfin hf).elim, ?_⟩
    simp only [hf]
    have : j - 1 + 1 = j := by omega
    rw [this]; exact hjm
  have hmaps : Set.MapsTo f { n : ℕ | ∀ hf : Set.Finite (Set.ofPred p), n < hf.toFinset.card }
      (Set.ofPred p) := fun j _ => hpf j
  have hmono : StrictMonoOn f { n : ℕ | ∀ hf : Set.Finite (Set.ofPred p), n < hf.toFinset.card } :=
    fun a _ b _ hab => fmono hab
  have key := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f hsurj hmaps hmono
    (show n - 1 ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred p), n < hf.toFinset.card } from
      fun hf => (hfin hf).elim)
  unfold beattyB
  rw [← key]
  simp only [hf]
  have : n - 1 + 1 = n := by omega
  rw [this]

lemma a_rec2 (n : ℕ) : a (n + 2) = if n % 2 = 0 then beattyA (a (n + 1)) else beattyB (a n) := by
  rw [a]

lemma a0 : a 0 = 1 := by
  rw [a]
  unfold beattyA
  have : ⌊((1 : ℕ) : ℝ) * h⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by rw [h_eq]; have := al_bounds.1; push_cast; linarith)]
    rw [h_eq]; obtain ⟨b1, b2⟩ := al_bounds; push_cast; constructor <;> linarith
  rw [this]; norm_num

lemma a1 : a 1 = 5 := by
  rw [a]
  have hA : beattyA 1 = 1 := by
    unfold beattyA
    rw [Nat.floor_eq_iff (by rw [h_eq]; have := al_bounds.1; push_cast; linarith)]
    rw [h_eq]; obtain ⟨b1, b2⟩ := al_bounds; push_cast; constructor <;> linarith
  rw [hA, B_formula 1 le_rfl, Nat.floor_eq_iff (by have := al_bounds.1; push_cast; linarith)]
  unfold al
  obtain ⟨c1, c2⟩ := sqrt5_bounds
  push_cast; constructor <;> linarith

noncomputable def x (m : ℕ) : ℕ := a (2 * m + 1)

lemma x_succ (m : ℕ) (hm : 1 ≤ x m) : x (m + 1) = ⌊(x m : ℝ) * al⌋₊ := by
  unfold x
  have := a_rec2 (2 * m + 1)
  have e : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
  rw [e] at this
  rw [this]
  have : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [this, if_false]
  exact B_formula _ hm

lemma x_pos (m : ℕ) : 1 ≤ x m := by
  induction m with
  | zero => show 1 ≤ a 1; rw [a1]; norm_num
  | succ m ih =>
    rw [x_succ m ih]
    apply Nat.le_floor
    obtain ⟨b1, b2⟩ := al_bounds
    have : (1 : ℝ) ≤ x m := by exact_mod_cast ih
    push_cast; nlinarith

lemma x_rec (m : ℕ) : (x (m + 2) : ℤ) = 6 * (x (m + 1) : ℤ) - 4 * (x m : ℤ) := by
  have h1 : x (m + 1) = ⌊(x m : ℝ) * al⌋₊ := x_succ m (x_pos m)
  have h2 : x (m + 2) = ⌊(x (m + 1) : ℝ) * al⌋₊ := x_succ (m + 1) (x_pos (m + 1))
  have := step2 (x m) (x_pos m)
  rw [h2, h1]
  exact this

lemma a_even (m : ℕ) : (a (2 * m + 2) : ℤ) = (x (m + 1) : ℤ) - 4 * (x m : ℤ) := by
  have := a_rec2 (2 * m)
  rw [this]
  have h0 : (2 * m) % 2 = 0 := by omega
  simp only [h0, if_true]
  unfold beattyA
  change ((⌊((x m : ℕ) : ℝ) * h⌋₊ : ℕ) : ℤ) = _
  rw [A_step _ (x_pos m)]
  rw [x_succ m (x_pos m)]

lemma x0 : x 0 = 5 := a1

lemma x1 : x 1 = 26 := by
  rw [x_succ 0 (x_pos 0), x0]
  rw [Nat.floor_eq_iff (by have := al_bounds.1; push_cast; linarith)]
  unfold al
  obtain ⟨c1, c2⟩ := sqrt5_bounds
  push_cast; constructor <;> linarith

lemma a_odd (m : ℕ) : a (2 * m + 1) = x m := rfl

lemma rec_even (m : ℕ) : (a (2 * m + 6) : ℤ) = 6 * (a (2 * m + 4) : ℤ) - 4 * (a (2 * m + 2) : ℤ) := by
  have e1 : 2 * m + 6 = 2 * (m + 2) + 2 := by ring
  have e2 : 2 * m + 4 = 2 * (m + 1) + 2 := by ring
  rw [e1, e2]
  have h1 := a_even (m + 2)
  have h2 := a_even (m + 1)
  have h3 := a_even m
  have r1 := x_rec (m + 1)
  have r2 := x_rec m
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 r1 r2 ⊢
  omega

lemma rec_all : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ) := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h4 : (a 4 : ℤ) = (x 2 : ℤ) - 4 * (x 1 : ℤ) := a_even 1
      have h2 : (a 2 : ℤ) = (x 1 : ℤ) - 4 * (x 0 : ℤ) := a_even 0
      have r := x_rec 0
      have := x0; have := x1
      have h0 := a0
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at *
      rw [h0]
      simp_all
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := rec_even m'
      have e1 : 2 * (m' + 1 + 2) = 2 * m' + 6 := by ring
      have e2 : 2 * m' + 6 - 2 = 2 * m' + 4 := by omega
      have e3 : 2 * m' + 6 - 4 = 2 * m' + 2 := by omega
      rw [e1, e2, e3]
      exact this
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have e1 : 2 * (m + 2) + 1 - 2 = 2 * (m + 1) + 1 := by omega
    have e2 : 2 * (m + 2) + 1 - 4 = 2 * m + 1 := by omega
    rw [e1, e2]
    exact x_rec m

lemma a2 : a 2 = 6 := by
  have := a_even 0
  simp only [Nat.mul_zero, Nat.zero_add] at this
  have h1 := x1
  have h0 := x0
  have : (a 2 : ℤ) = 6 := by rw [this, h1, h0]; norm_num
  exact_mod_cast this

lemma a3 : a 3 = 26 := by
  have : a 3 = x 1 := rfl
  rw [this, x1]

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * (4 * X ^ 4 - 6 * X ^ 2 + 1) =
      -((X + 1) * (4 * X ^ 2 - 4 * X - 1)) := by
  have hP : (4 * X ^ 4 - 6 * X ^ 2 + 1 : PowerSeries ℤ) = C (4 : ℤ) * X ^ 4 - C (6 : ℤ) * X ^ 2 + 1 := by
    simp
  have hR : -((X + 1) * (4 * X ^ 2 - 4 * X - 1) : PowerSeries ℤ) = C (-4 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 1 + 1 := by
    simp only [map_neg, map_ofNat]; ring
  rw [hP, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (C _), map_add, map_sub, coeff_C_mul,
    coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one, coeff_C]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · simp [a0]
    · simp [a1]
    · simp [a2, a0]
    · simp [a3, a1]
  · have := rec_all n hn
    have e1 : ¬ n < 4 := by omega
    simp [e1, hn, show 2 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 3 by omega, show n ≠ 1 by omega]
    omega

end OMA.S_oeis_a022165

theorem OMA.solution : type_of% @OMA.S_oeis_a022165.main := by
  refine ⟨OMA.S_oeis_a022165.rec_all, OMA.S_oeis_a022165.gf⟩
