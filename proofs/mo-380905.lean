import OMAStatements.S_mo_380905
import Mathlib

open OMA.S_mo_380905

private theorem between_iff {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n+2) :
    between (key n k) (key n x) (key n (k+1)) ↔ k+1 < x := by
  unfold between key
  split <;> split <;> split <;> omega

private theorem cross_iff {n k a b : ℕ} (hk : k ≤ n) (hab : a < b) (hb : b ≤ n+2) :
    cross n k (a,b) ↔ a < k ∧ k+1 < b := by
  simp only [cross, between_iff hk (show a ≤ n+2 by omega), between_iff hk hb, Xor]
  omega

private def toDiag {n : ℕ} : Root n → Diag n
  | .inl i => ⟨(i.val,i.val+1), by
      have h := i.property
      dsimp only
      simp only [ne_eq, Prod.mk.injEq]
      omega⟩
  | .inr s => ⟨(s.val.1-1,s.val.2+2), by
      have h := s.property
      dsimp only
      simp only [ne_eq, Prod.mk.injEq]
      omega⟩

private theorem to_bij (n : ℕ) : Function.Bijective (@toDiag n) := by
  constructor
  · intro a b h
    have h₁ := congrArg (fun d : Diag n => d.val.1) h
    have h₂ := congrArg (fun d : Diag n => d.val.2) h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (Subtype.ext h₁)
      | inr s =>
        simp only [toDiag] at h₁ h₂
        have hs := s.property
        omega
    | inr s =>
      cases b with
      | inl i =>
        simp only [toDiag] at h₁ h₂
        have hs := s.property
        omega
      | inr t =>
        simp only [toDiag] at h₁ h₂
        have hs := s.property
        have ht := t.property
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (by omega) (by omega)))
  · rintro ⟨⟨a,b⟩,h⟩
    dsimp only at h
    simp only [ne_eq, Prod.mk.injEq] at h
    by_cases he : b = a+1
    · exact ⟨.inl ⟨a, by omega⟩, Subtype.ext (Prod.ext rfl he.symm)⟩
    · refine ⟨.inr ⟨(a+1,b-2), by dsimp only; omega⟩, Subtype.ext ?_⟩
      apply Prod.ext <;> simp only [toDiag] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_380905.main := by
  classical
  intro n
  let e := Equiv.ofBijective (@toDiag n) (to_bij n)
  refine ⟨e, fun _ => rfl, ?_⟩
  intro ε k d
  obtain ⟨r,rfl⟩ := e.surjective d
  rw [e.symm_apply_apply]
  have hk := k.property
  cases r with
  | inl i =>
    have hi := i.property
    change _ = ε k * ((if cross n k.val (i.val,i.val+1) then (1:ℤ) else 0) - (if (i.val,i.val+1) = (k.val,k.val+1) then 1 else 0))
    rw [cross_iff hk.2 (by omega) (by omega)]
    by_cases h : i.val = k.val <;> simp [coord, h]
    intro h₁ h₂
    exact (lt_asymm h₁ h₂).elim
  | inr s =>
    have hs := s.property
    change _ = ε k * ((if cross n k.val (s.val.1-1,s.val.2+2) then (1:ℤ) else 0) - (if (s.val.1-1,s.val.2+2) = (k.val,k.val+1) then 1 else 0))
    rw [cross_iff hk.2 (by omega) (by omega)]
    have he : (s.val.1-1,s.val.2+2) ≠ (k.val,k.val+1) := by
      intro hc
      have h₁ := congrArg Prod.fst hc
      have h₂ := congrArg Prod.snd hc
      dsimp only at h₁ h₂
      omega
    have h' : s.val.1-1 < k.val ∧ k.val ≤ s.val.2 ↔ s.val.1 ≤ k.val ∧ k.val ≤ s.val.2 := by omega
    simp [coord, h', he]
