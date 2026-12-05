import OMAStatements.S_mo_359456
import Mathlib

open OMA.S_mo_359456

private lemma full (b : ℕ) : cols b 0 = ⊤ := by
  apply top_unique
  intro x _ n hn
  omega

private def a : ℕ → ℤ
  | 0 => 0
  | m+1 => 1 + 3 * a m

private lemma notBoundary : (fun _ : ℕ => (1:ℤ)) ∉ d.range := by
  classical
  rintro ⟨x,hx⟩
  have recu (n : ℕ) : x n - 3*x (n+1) = 1 := congrFun hx n
  let f := fun n => (2*x n+1).natAbs
  have exi : ∃ m, ∃ n, f n = m := ⟨_,0,rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec exi
  have eqn : 2*x n+1 = 3*(2*x (n+1)+1) := by linarith [recu n]
  have hlt : f (n+1) < f n := by
    change (2*x (n+1)+1).natAbs < (2*x n+1).natAbs
    rw [eqn, Int.natAbs_mul]
    have pos : 0 < (2*x (n+1)+1).natAbs := Int.natAbs_pos.mpr (by omega)
    change _ < 3 * _
    omega
  have := Nat.find_min' exi (show ∃ i, f i = f (n+1) from ⟨_,rfl⟩)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_359456.main := by
  constructor
  · intro b
    constructor
    · apply top_unique
      rw [← full b]
      exact le_iSup (cols b) 0
    · apply bot_unique
      intro x hx
      change x = 0
      ext n
      exact (AddSubgroup.mem_iInf.mp hx (-(n:ℤ)-b-1)) n (by omega)
  constructor
  · apply top_unique
    have h : homCols 0 = ⊤ := by
      rw [homCols, full, AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective _)]
    rw [← h]
    exact le_iSup homCols 0
  · let y : P := fun _ => 1
    let q := QuotientAddGroup.mk' d.range
    have hm : q y ∈ ⨅ k : ℤ, homCols k := by
      apply AddSubgroup.mem_iInf.mpr
      intro k
      let x : P := fun n => a (k.natAbs - n)
      refine ⟨y - d x, ?_, ?_⟩
      · intro n hn
        have hn' : n < k.natAbs := by
          have ht : -k ≤ ((-k).natAbs : ℤ) := Int.le_natAbs
          simp only [Int.natAbs_neg] at ht
          omega
        have he : k.natAbs - n = (k.natAbs - (n+1))+1 := by omega
        change 1 - (a (k.natAbs-n) - 3*a (k.natAbs-(n+1))) = 0
        rw [he, a]; ring
      · change q (y - d x) = q y
        rw [map_sub]
        have hz : q (d x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
        simp [hz]
    intro he
    rw [he] at hm
    exact notBoundary ((QuotientAddGroup.eq_zero_iff y).mp hm)
