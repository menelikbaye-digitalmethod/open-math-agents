import OMAStatements.S_oeis_a220752
-- A220752 (Alex Ratushnyak): an explicit polynomial family with separated binary blocks.
-- Proof by AndrewG179 with OpenAI assistance. Block-family search: lit-1;
-- binary block lemma: lit-4; independent arithmetic replay: lit-lead.

namespace A220752Packed

/-- Coefficients are in ascending order. -/
def horner (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * horner B l

/-- XOR commutes with adjoining a digit when both input digits and their XOR fit. -/
theorem xor_digit {e a b : ℕ} (x y : ℕ) (ha : a < 2^e) (hb : b < 2^e)
    (hc : a ^^^ b < 2^e) :
    (a + 2^e * x) ^^^ (b + 2^e * y) = (a ^^^ b) + 2^e * (x ^^^ y) := by
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a ^^^ b)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hc]
  split_ifs <;> simp only [Nat.testBit_xor]

/-- For two equal-length lists, bounded input and output coefficients suffice. -/
theorem horner_xor {e : ℕ} (u v : List ℕ) (hlen : u.length = v.length)
    (hu : ∀ a ∈ u, a < 2^e) (hv : ∀ b ∈ v, b < 2^e)
    (hc : ∀ c ∈ List.zipWith Nat.xor u v, c < 2^e) :
    horner (2^e) u ^^^ horner (2^e) v =
      horner (2^e) (List.zipWith Nat.xor u v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [horner]
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith, List.mem_cons, forall_eq_or_imp] at hu hv hc
      simp only [horner, List.zipWith]
      rw [xor_digit _ _ hu.1 hv.1 hc.1, ih v hlen hu.2 hv.2 hc.2]
      rfl

end A220752Packed

namespace A220752Family
open A220752Packed OMA.S_oeis_a220752
private def J (B : ℕ) := horner B [198, 1416]
private def K (B : ℕ) := horner B [13364, 276620, 834592]
private def N (B : ℕ) := horner B [88972509, 3022387278, 49379661240, 215828553856, 338926928384]
private def TJ0 (B : ℕ) := horner B [19701, 281076, 1002528]
private def TK0 (B : ℕ) := horner B [89304930, 3696887990, 49413216984, 230864839040, 348271903232]
private def TK1 (B : ℕ) := horner B [89318295, 3697164610, 49414051576, 230864839040, 348271903232]
private def TN0 (B : ℕ) := horner B [3958053723363795, 268909380804534141, 8960844807890806422, 168447267982049926352, 1901648126847542672416, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728]
private def TN1 (B : ℕ) := horner B [3958053812336305, 268909383826921419, 8960844857270467662, 168447268197878480208, 1901648127186469600800, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728]

private lemma tri_eq_of_double (x y : ℕ) (h : x*(x+1)=y*2) : tri x=y := by
  unfold tri
  rw [h, Nat.mul_div_cancel _ (by decide : 0<2)]
private theorem eqTJ0 (B : ℕ) : tri (J B) = TJ0 B := by
  apply tri_eq_of_double
  simp only [J, TJ0, horner]
  ring
private theorem eqTK0 (B : ℕ) : tri (K B) = TK0 B := by
  apply tri_eq_of_double
  simp only [K, TK0, horner]
  ring
private theorem eqTK1 (B : ℕ) : tri (K B + 1) = TK1 B := by
  apply tri_eq_of_double
  simp only [K, TK1, horner]
  ring
private theorem eqTN0 (B : ℕ) : tri (N B) = TN0 B := by
  apply tri_eq_of_double
  simp only [N, TN0, horner]
  ring
private theorem eqTN1 (B : ℕ) : tri (N B + 1) = TN1 B := by
  apply tri_eq_of_double
  simp only [N, TN1, horner]
  ring
private theorem edgeN (e : ℕ) (hB : 2^80 ≤ (2:ℕ)^e) :
    tri (N (2^e)) ^^^ tri (N (2^e) + 1) = tri (K (2^e)) := by
  rw [eqTN0, eqTN1, eqTK0]
  unfold TN0 TN1 TK0
  have hu : ∀ c ∈ ([3958053723363795, 268909380804534141, 8960844807890806422, 168447267982049926352, 1901648126847542672416, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728] : List ℕ), c < 2^80 := by decide
  have hv : ∀ c ∈ ([3958053812336305, 268909383826921419, 8960844857270467662, 168447268197878480208, 1901648127186469600800, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728] : List ℕ), c < 2^80 := by decide
  have hz : List.zipWith Nat.xor ([3958053723363795, 268909380804534141, 8960844807890806422, 168447267982049926352, 1901648126847542672416, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728] : List ℕ) [3958053812336305, 268909383826921419, 8960844857270467662, 168447268197878480208, 1901648127186469600800, 11681909311847794440192, 40027079238501806870528, 73150108815974799048704, 57435731391906532425728] = [89304930, 3696887990, 49413216984, 230864839040, 348271903232, 0, 0, 0, 0] := by decide
  have hw : ∀ c ∈ ([89304930, 3696887990, 49413216984, 230864839040, 348271903232, 0, 0, 0, 0] : List ℕ), c < 2^80 := by decide
  rw [horner_xor _ _ (by decide) (fun c hc => lt_of_lt_of_le (hu c hc) hB)
    (fun c hc => lt_of_lt_of_le (hv c hc) hB) (fun c hc => lt_of_lt_of_le (hw c (hz ▸ hc)) hB), hz]
  simp [horner]
private theorem edgeK (e : ℕ) (hB : 2^80 ≤ (2:ℕ)^e) :
    tri (K (2^e)) ^^^ tri (K (2^e) + 1) = tri (J (2^e)) := by
  rw [eqTK0, eqTK1, eqTJ0]
  unfold TK0 TK1 TJ0
  have hu : ∀ c ∈ ([89304930, 3696887990, 49413216984, 230864839040, 348271903232] : List ℕ), c < 2^80 := by decide
  have hv : ∀ c ∈ ([89318295, 3697164610, 49414051576, 230864839040, 348271903232] : List ℕ), c < 2^80 := by decide
  have hz : List.zipWith Nat.xor ([89304930, 3696887990, 49413216984, 230864839040, 348271903232] : List ℕ) [89318295, 3697164610, 49414051576, 230864839040, 348271903232] = [19701, 281076, 1002528, 0, 0] := by decide
  have hw : ∀ c ∈ ([19701, 281076, 1002528, 0, 0] : List ℕ), c < 2^80 := by decide
  rw [horner_xor _ _ (by decide) (fun c hc => lt_of_lt_of_le (hu c hc) hB)
    (fun c hc => lt_of_lt_of_le (hv c hc) hB) (fun c hc => lt_of_lt_of_le (hw c (hz ▸ hc)) hB), hz]
  simp [horner]

private theorem exists_large (m : ℕ) : ∃ n, XorPos n ∧ (∃ k, tri n ^^^ tri (n+1) = tri k ∧ XorPos k) ∧ m < n := by
  let e := m+80
  let B : ℕ := 2^e
  have hb : (2:ℕ)^80 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have hn := edgeN e hb
  have hk := edgeK e hb
  refine ⟨N B, ⟨K B, hn⟩, ⟨K B, hn, J B, hk⟩, ?_⟩
  have he : e < 2^e := Nat.lt_two_pow_self
  have hm : m < B := by dsimp [B]; dsimp [e] at *; omega
  have h1 : 1 ≤ horner B [3022387278,49379661240,215828553856,338926928384] := by simp only [horner]; omega
  have h2 := Nat.mul_le_mul_left B h1
  simp only [Nat.mul_one] at h2
  change m < 88972509 + B * horner B [3022387278,49379661240,215828553856,338926928384]
  omega

end A220752Family

theorem OMA.solution : type_of% @OMA.S_oeis_a220752.main := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨n, hx, hy, hn⟩ := A220752Family.exists_large m
  exact ⟨n, ⟨hx, hy⟩, hn⟩
