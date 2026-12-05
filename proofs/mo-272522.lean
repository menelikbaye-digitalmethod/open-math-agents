import OMAStatements.S_mo_272522
import Mathlib

namespace OMA.S_mo_272522
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
private abbrev H := HahnSeries G ℝ
private lemma cm {x y : H (G := G)} (hx : Om x) (hy : Om y) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_single (0,0)
  · rintro ⟨i,j⟩ hm hn
    obtain ⟨hi,hj,e⟩ := Finset.mem_antidiagonal.mp hm
    have hi' := (HahnSeries.mem_support x i).mp hi
    have hj' := (HahnSeries.mem_support y j).mp hj
    have ai : i ≤ 0 := le_of_not_gt (fun h => hi' (hx.1 i h))
    have aj : j ≤ 0 := le_of_not_gt (fun h => hj' (hy.1 j h))
    change i+j = 0 at e
    exact (hn (Prod.ext (by dsimp; grind) (by dsimp; grind))).elim
  · intro h
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr ⟨(HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul hn), (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul hn), zero_add _⟩)

private lemma mulOm {x y : H (G := G)} (hx : Om x) (hy : Om y) : Om (x*y) := by
  constructor
  · intro a ha
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hm
    have e := (Finset.mem_antidiagonal.mp hm).2.2
    change i+j = a at e
    by_cases hi : 0 < i
    · simp [hx.1 _ hi]
    · have hj : 0 < j := by grind
      simp [hy.1 _ hj]
  · obtain ⟨a,ha⟩ := hx.2
    obtain ⟨b,hb⟩ := hy.2
    exact ⟨a*b, by rw [cm hx hy, ha, hb, Int.cast_mul]⟩

private lemma unitCoeff {x : H (G := G)} (h : OmUnit x) : ∃ n : ℤ, x.coeff 0 * n = 1 := by
  obtain ⟨hx,y,hy,e⟩ := h
  obtain ⟨n,hn⟩ := hy.2
  exact ⟨n, by rw [← hn, ← cm hx hy, e]; simp [HahnSeries.coeff_one]⟩

private lemma nonzeroCoeff {x : H (G := G)} (h : OmIrred x) : x.coeff 0 ≠ 0 := by
  intro hz
  let a : H (G := G) := HahnSeries.C 2
  let b : H (G := G) := (2:ℝ)⁻¹ • x
  have ac : a.coeff 0 = 2 := by simp [a,HahnSeries.C_apply,HahnSeries.coeff_single]
  have bc : b.coeff 0 = 0 := by simp [b,HahnSeries.coeff_smul,hz]
  have ha : Om a := ⟨fun i hi => by simp [a,HahnSeries.C_apply,HahnSeries.coeff_single,ne_of_gt hi], 2, by simpa using ac⟩
  have hb : Om b := ⟨fun i hi => by simp [b,HahnSeries.coeff_smul,h.1.1 i hi], 0, by simpa using bc⟩
  have e : x = a*b := by rw [show a*b = (2:ℝ) • ((2:ℝ)⁻¹ • x) from HahnSeries.C_mul_eq_smul, smul_smul]; norm_num
  rcases h.2.2 a b ha hb e with hu|hu
  · obtain ⟨n,hn⟩ := unitCoeff hu
    rw [ac] at hn
    have : 2*n = 1 := by exact_mod_cast hn
    omega
  · obtain ⟨n,hn⟩ := unitCoeff hu
    simp [bc] at hn
end OMA.S_mo_272522

open OMA.S_mo_272522 in
theorem OMA.solution : type_of% @OMA.S_mo_272522.main := by
  intro G _ _ _ g hg ⟨u,L,hu,hL,e⟩
  have aux : Om L.prod ∧ L.prod.coeff 0 ≠ 0 := by
    clear e
    induction L with
    | nil => simp [Om,HahnSeries.coeff_one]; exact ⟨fun a ha => ne_of_gt ha, 1, by simp⟩
    | cons x xs ih =>
      have hx := hL x (by simp)
      have hi := ih (fun y hy => hL y (by simp [hy]))
      simp only [List.prod_cons]
      exact ⟨mulOm hx.1 hi.1, by rw [cm hx.1 hi.1]; exact mul_ne_zero (nonzeroCoeff hx) hi.2⟩
  obtain ⟨n,hn⟩ := unitCoeff hu
  have un : u.coeff 0 ≠ 0 := by intro h; simp [h] at hn
  have bad := mul_ne_zero un aux.2
  rw [← cm hu.1 aux.1,e,HahnSeries.coeff_single,if_neg (ne_of_gt (show 0 > g from hg))] at bad
  exact bad rfl
