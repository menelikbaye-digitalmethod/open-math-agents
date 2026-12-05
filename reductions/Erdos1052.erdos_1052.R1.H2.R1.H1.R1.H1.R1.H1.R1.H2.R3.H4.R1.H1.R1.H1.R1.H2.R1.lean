import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1

/-!
# Branching reduction for the 19-branch in Erdős 1052

For the state `(l=48, b=19, c=2, D=131072, X={11,13,19})`, cutoff `z=48` yields four
eligible successors `31, 37, 43, 47`. Rational charge bounds close the branches at
`43` and `47`, as well as three of the six successors of `31` (`61, 71, 103`), using
18 finite witness states. Four surviving sub-branches remain:
`19 → 31 → 37` (`H1`), `19 → 31 → 43` (`H2`), `19 → 31 → 47` (`H3`), and `19 → 37` (`H4`).
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

/-- The surviving sub-branch 19 → 31 → 37. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 46 37 2 8388608 {11,13,31,37} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The surviving sub-branch 19 → 31 → 43. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 46 43 2 16777216 {13,19,31,43} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The surviving sub-branch 19 → 31 → 47. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 46 47 1 67108864 {11,13,19,31,47} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The surviving sub-branch 19 → 37. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 47 37 2 262144 {11,13,37} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

lemma step_0 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 47 31 2 4194304 {11,13,19,31}) (hc1 : W 47 37 2 262144 {11,13,37}) (hc2 : W 47 43 2 524288 {13,19,43}) (hc3 : W 47 47 1 2097152 {11,13,19,47}) : let K : ℕ := 3^(2+1)*(∏f∈({11,13,19}:Finset ℕ),f); 2*K ≤ 131072 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((131072:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,13,19}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (19+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,13,19}:Finset ℕ),cost f) < 1-((131072:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 19 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 47 y (2-j.val) (131072*2^k.val) (insert y ({11,13,19} \ U)) := by
  refine Or.inr ⟨48,144,7,(fun f => if f=13 then (1/51:ℚ) else (2/143:ℚ)),(1/70:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=31 ∧ (2-j.val)=2 ∧ (131072*2^k.val)=4194304 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19} \ U)={11,13,19,31}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=37 ∧ (2-j.val)=2 ∧ (131072*2^k.val)=262144 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19} \ U)={11,13,37}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=43 ∧ (2-j.val)=2 ∧ (131072*2^k.val)=524288 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19} \ U)={13,19,43}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=47 ∧ (2-j.val)=1 ∧ (131072*2^k.val)=2097152 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19} \ U)={11,13,19,47}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
  · rw [h4, h1, h2, h3]; exact hc3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_1 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 46 37 2 8388608 {11,13,31,37}) (hc1 : W 46 43 2 16777216 {13,19,31,43}) (hc2 : W 46 47 1 67108864 {11,13,19,31,47}) (hc3 : W 46 61 2 8388608 {11,13,19,61}) (hc4 : W 46 71 0 33554432 {11,13,19,31,71}) (hc5 : W 46 103 2 33554432 {11,19,31,103}) : let K : ℕ := 3^(2+1)*(∏f∈({11,13,19,31}:Finset ℕ),f); 2*K ≤ 4194304 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((4194304:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,31}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,13,19,31}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (31+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,31}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,13,19,31}:Finset ℕ),cost f) < 1-((4194304:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,31}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 31 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 46 y (2-j.val) (4194304*2^k.val) (insert y ({11,13,19,31} \ U)) := by
  refine Or.inr ⟨104,312,7,(fun f => if f=19 then (1/75:ℚ) else (2/311:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=37 ∧ (2-j.val)=2 ∧ (4194304*2^k.val)=8388608 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={11,13,31,37}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=43 ∧ (2-j.val)=2 ∧ (4194304*2^k.val)=16777216 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={13,19,31,43}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=47 ∧ (2-j.val)=1 ∧ (4194304*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={11,13,19,31,47}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=61 ∧ (2-j.val)=2 ∧ (4194304*2^k.val)=8388608 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={11,13,19,61}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=71 ∧ (2-j.val)=0 ∧ (4194304*2^k.val)=33554432 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={11,13,19,31,71}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (2-j.val)=2 ∧ (4194304*2^k.val)=33554432 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,31} \ U)={11,19,31,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
  · rw [h4, h1, h2, h3]; exact hc3
  · rw [h4, h1, h2, h3]; exact hc4
  · rw [h4, h1, h2, h3]; exact hc5
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_2 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 71 0 67108864 {11,13,19,61,71}) (hc1 : W 45 103 2 67108864 {11,19,61,103}) (hc2 : W 45 113 1 16777216 {11,13,61,113}) (hc3 : W 45 127 2 1073741824 {11,13,19,61,127}) : let K : ℕ := 3^(2+1)*(∏f∈({11,13,19,61}:Finset ℕ),f); 2*K ≤ 8388608 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((8388608:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,61}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,13,19,61}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (61+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,61}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,13,19,61}:Finset ℕ),cost f) < 1-((8388608:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,61}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 61 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (2-j.val) (8388608*2^k.val) (insert y ({11,13,19,61} \ U)) := by
  refine Or.inr ⟨128,256,13,(fun f => if f=19 then (1/75:ℚ) else (2/255:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=71 ∧ (2-j.val)=0 ∧ (8388608*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,61} \ U)={11,13,19,61,71}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (2-j.val)=2 ∧ (8388608*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,61} \ U)={11,19,61,103}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=113 ∧ (2-j.val)=1 ∧ (8388608*2^k.val)=16777216 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,61} \ U)={11,13,61,113}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (2-j.val)=2 ∧ (8388608*2^k.val)=1073741824 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,61} \ U)={11,13,19,61,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
  · rw [h4, h1, h2, h3]; exact hc3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_3 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 103 0 536870912 {11,19,61,71,103}) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,19,61,71}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,61,71}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,19,61,71}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (71+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,19,61,71}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,19,61,71}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,19,61,71}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 71 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (67108864*2^k.val) (insert y ({11,13,19,61,71} \ U)) := by
  refine Or.inr ⟨104,1248,7,(fun f => if f=11 then (1/512:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=71 then (1/141:ℚ) else (2/1247:ℚ)),(2/1247:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (67108864*2^k.val)=536870912 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,19,61,71} \ U)={11,19,61,71,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_4 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 43 127 0 68719476736 {11,19,61,71,103,127}) : let K : ℕ := 3^(0+1)*(∏f∈({11,19,61,71,103}:Finset ℕ),f); 2*K ≤ 536870912 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((536870912:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,19,61,71,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,19,61,71,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,19,61,71,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,19,61,71,103}:Finset ℕ),cost f) < 1-((536870912:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,19,61,71,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (536870912*2^k.val) (insert y ({11,19,61,71,103} \ U)) := by
  refine Or.inr ⟨128,384,13,(fun f => if f=19 then (1/75:ℚ) else if f=71 then (1/141:ℚ) else (2/383:ℚ)),(2/383:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (0-j.val)=0 ∧ (536870912*2^k.val)=68719476736 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,19,61,71,103} \ U)={11,19,61,71,103,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_5 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,19,61,71,103,127}:Finset ℕ),f); 2*K ≤ 68719476736 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((68719476736:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,19,61,71,103,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,19,61,71,103,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,19,61,71,103,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,19,61,71,103,127}:Finset ℕ),cost f) < 1-((68719476736:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,19,61,71,103,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 42 y (0-j.val) (68719476736*2^k.val) (insert y ({11,19,61,71,103,127} \ U)) := by
  refine Or.inr ⟨128,768,13,(fun f => if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=71 then (1/141:ℚ) else (2/767:ℚ)),(2/767:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_6 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 113 1 134217728 {11,61,103,113}) (hc1 : W 44 127 2 8589934592 {11,19,61,103,127}) : let K : ℕ := 3^(2+1)*(∏f∈({11,19,61,103}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,19,61,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,19,61,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,61,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,19,61,103}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,61,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (2-j.val) (67108864*2^k.val) (insert y ({11,19,61,103} \ U)) := by
  refine Or.inr ⟨128,384,13,(fun f => if f=19 then (1/75:ℚ) else (2/383:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=113 ∧ (2-j.val)=1 ∧ (67108864*2^k.val)=134217728 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,19,61,103} \ U)={11,61,103,113}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (2-j.val)=2 ∧ (67108864*2^k.val)=8589934592 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,19,61,103} \ U)={11,19,61,103,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_7 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(1+1)*(∏f∈({11,61,103,113}:Finset ℕ),f); 2*K ≤ 134217728 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((134217728:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,61,103,113}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({11,61,103,113}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (113+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,61,103,113}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({11,61,103,113}:Finset ℕ),cost f) < 1-((134217728:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,61,103,113}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 113 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (1-j.val) (134217728*2^k.val) (insert y ({11,61,103,113} \ U)) := by
  refine Or.inr ⟨114,1140,7,(fun f => if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else (2/1139:ℚ)),(7/512:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_8 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 43 131 1 34359738368 {19,61,103,127,131}) : let K : ℕ := 3^(2+1)*(∏f∈({11,19,61,103,127}:Finset ℕ),f); 2*K ≤ 8589934592 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((8589934592:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,19,61,103,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,19,61,103,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,61,103,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,19,61,103,127}:Finset ℕ),cost f) < 1-((8589934592:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,61,103,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (2-j.val) (8589934592*2^k.val) (insert y ({11,19,61,103,127} \ U)) := by
  refine Or.inr ⟨132,1056,13,(fun f => if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else (2/1055:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=131 ∧ (2-j.val)=1 ∧ (8589934592*2^k.val)=34359738368 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,19,61,103,127} \ U)={19,61,103,127,131}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_9 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(1+1)*(∏f∈({19,61,103,127,131}:Finset ℕ),f); 2*K ≤ 34359738368 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((34359738368:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({19,61,103,127,131}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({19,61,103,127,131}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (131+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({19,61,103,127,131}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({19,61,103,127,131}:Finset ℕ),cost f) < 1-((34359738368:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({19,61,103,127,131}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 131 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 42 y (1-j.val) (34359738368*2^k.val) (insert y ({19,61,103,127,131} \ U)) := by
  refine Or.inr ⟨132,660,13,(fun f => if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else if f=131 then (1/261:ℚ) else (2/659:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_10 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(1+1)*(∏f∈({11,13,61,113}:Finset ℕ),f); 2*K ≤ 16777216 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((16777216:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,61,113}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({11,13,61,113}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (113+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,13,61,113}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({11,13,61,113}:Finset ℕ),cost f) < 1-((16777216:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,13,61,113}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 113 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (1-j.val) (16777216*2^k.val) (insert y ({11,13,61,113} \ U)) := by
  refine Or.inr ⟨114,456,7,(fun f => (2/455:ℚ)),(3/256:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_11 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(2+1)*(∏f∈({11,13,19,61,127}:Finset ℕ),f); 2*K ≤ 1073741824 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((1073741824:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,61,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,13,19,61,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,61,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,13,19,61,127}:Finset ℕ),cost f) < 1-((1073741824:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,13,19,61,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (2-j.val) (1073741824*2^k.val) (insert y ({11,13,19,61,127} \ U)) := by
  refine Or.inr ⟨128,512,13,(fun f => if f=11 then (1/128:ℚ) else if f=19 then (1/75:ℚ) else if f=61 then (1/243:ℚ) else (2/511:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_12 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,19,31,71}:Finset ℕ),f); 2*K ≤ 33554432 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((33554432:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,31,71}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,19,31,71}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (71+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,19,31,71}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,19,31,71}:Finset ℕ),cost f) < 1-((33554432:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,19,31,71}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 71 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (0-j.val) (33554432*2^k.val) (insert y ({11,13,19,31,71} \ U)) := by
  refine Or.inr ⟨72,1440,7,(fun f => if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/495:ℚ) else if f=71 then (1/141:ℚ) else (2/1439:ℚ)),(2/1439:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_13 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(2+1)*(∏f∈({11,19,31,103}:Finset ℕ),f); 2*K ≤ 33554432 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((33554432:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,19,31,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({11,19,31,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,31,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({11,19,31,103}:Finset ℕ),cost f) < 1-((33554432:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({11,19,31,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (2-j.val) (33554432*2^k.val) (insert y ({11,19,31,103} \ U)) := by
  refine Or.inr ⟨104,520,7,(fun f => if f=11 then (5/1024:ℚ) else if f=19 then (1/75:ℚ) else (2/519:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_14 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 46 47 1 8388608 {13,19,43,47}) : let K : ℕ := 3^(2+1)*(∏f∈({13,19,43}:Finset ℕ),f); 2*K ≤ 524288 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((524288:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({13,19,43}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (2+2), ∀ U∈({13,19,43}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (43+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({13,19,43}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((2:ℚ)*rate+∑f∈({13,19,43}:Finset ℕ),cost f) < 1-((524288:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (2+1), ∀ U∈({13,19,43}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 43 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 46 y (2-j.val) (524288*2^k.val) (insert y ({13,19,43} \ U)) := by
  refine Or.inr ⟨48,768,7,(fun f => if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else (2/767:ℚ)),(1/70:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=47 ∧ (2-j.val)=1 ∧ (524288*2^k.val)=8388608 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43} \ U)={13,19,43,47}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_15 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 103 1 67108864 {19,43,47,103}) : let K : ℕ := 3^(1+1)*(∏f∈({13,19,43,47}:Finset ℕ),f); 2*K ≤ 8388608 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((8388608:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({13,19,43,47}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({13,19,43,47}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (47+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({13,19,43,47}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({13,19,43,47}:Finset ℕ),cost f) < 1-((8388608:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({13,19,43,47}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 47 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (1-j.val) (8388608*2^k.val) (insert y ({13,19,43,47} \ U)) := by
  refine Or.inr ⟨104,312,7,(fun f => if f=19 then (1/75:ℚ) else (2/311:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (1-j.val)=1 ∧ (8388608*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47} \ U)={19,43,47,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_16 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(1+1)*(∏f∈({19,43,47,103}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({19,43,47,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({19,43,47,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({19,43,47,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({19,43,47,103}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({19,43,47,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (1-j.val) (67108864*2^k.val) (insert y ({19,43,47,103} \ U)) := by
  refine Or.inr ⟨104,520,7,(fun f => if f=19 then (1/75:ℚ) else (2/519:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_17 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(1+1)*(∏f∈({11,13,19,47}:Finset ℕ),f); 2*K ≤ 2097152 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((2097152:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,19,47}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (1+2), ∀ U∈({11,13,19,47}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (47+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,13,19,47}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((1:ℚ)*rate+∑f∈({11,13,19,47}:Finset ℕ),cost f) < 1-((2097152:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (1+1), ∀ U∈({11,13,19,47}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 47 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 46 y (1-j.val) (2097152*2^k.val) (insert y ({11,13,19,47} \ U)) := by
  refine Or.inr ⟨48,192,7,(fun f => if f=13 then (1/51:ℚ) else if f=19 then (1/75:ℚ) else (2/191:ℚ)),(1/95:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1.H2 := by
  let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
    let K := 3^(c+1)*(∏f∈X,f)
    2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
    2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
    (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
     2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
     ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
    ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
     1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
     W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
  let valid (W : Family) : Prop :=
    (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
  change (∃ W : Family, W 46 37 2 8388608 {11,13,31,37} ∧ valid W) →
    (∃ W : Family, W 46 43 2 16777216 {13,19,31,43} ∧ valid W) →
    (∃ W : Family, W 46 47 1 67108864 {11,13,19,31,47} ∧ valid W) →
    (∃ W : Family, W 47 37 2 262144 {11,13,37} ∧ valid W) →
    (∃ W : Family, W 48 19 2 131072 {11,13,19} ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩ ⟨E,he,ze,se⟩
  let Finite : Family := fun l b c D X =>
    (l=48 ∧ b=19 ∧ c=2 ∧ D=131072 ∧ X={11,13,19}) ∨
    (l=47 ∧ b=31 ∧ c=2 ∧ D=4194304 ∧ X={11,13,19,31}) ∨
    (l=46 ∧ b=61 ∧ c=2 ∧ D=8388608 ∧ X={11,13,19,61}) ∨
    (l=45 ∧ b=71 ∧ c=0 ∧ D=67108864 ∧ X={11,13,19,61,71}) ∨
    (l=44 ∧ b=103 ∧ c=0 ∧ D=536870912 ∧ X={11,19,61,71,103}) ∨
    (l=43 ∧ b=127 ∧ c=0 ∧ D=68719476736 ∧ X={11,19,61,71,103,127}) ∨
    (l=45 ∧ b=103 ∧ c=2 ∧ D=67108864 ∧ X={11,19,61,103}) ∨
    (l=44 ∧ b=113 ∧ c=1 ∧ D=134217728 ∧ X={11,61,103,113}) ∨
    (l=44 ∧ b=127 ∧ c=2 ∧ D=8589934592 ∧ X={11,19,61,103,127}) ∨
    (l=43 ∧ b=131 ∧ c=1 ∧ D=34359738368 ∧ X={19,61,103,127,131}) ∨
    (l=45 ∧ b=113 ∧ c=1 ∧ D=16777216 ∧ X={11,13,61,113}) ∨
    (l=45 ∧ b=127 ∧ c=2 ∧ D=1073741824 ∧ X={11,13,19,61,127}) ∨
    (l=46 ∧ b=71 ∧ c=0 ∧ D=33554432 ∧ X={11,13,19,31,71}) ∨
    (l=46 ∧ b=103 ∧ c=2 ∧ D=33554432 ∧ X={11,19,31,103}) ∨
    (l=47 ∧ b=43 ∧ c=2 ∧ D=524288 ∧ X={13,19,43}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=8388608 ∧ X={13,19,43,47}) ∨
    (l=45 ∧ b=103 ∧ c=1 ∧ D=67108864 ∧ X={19,43,47,103}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=2097152 ∧ X={11,13,19,47})
  let V : Family := fun l b c D X => Finite l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X ∨ E l b c D X
  have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU; dsimp only; intro hk hlo hhi hy hn
      exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  refine ⟨V, Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩), ?_, ?_⟩
  · intro b c D X h
    rcases h with h | h | h | h | h
    · simp [Finite] at h
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
    · exact zc _ _ _ _ h
    · exact ze _ _ _ _ h
  · intro l b c D X h
    rcases h with h | h | h | h | h
    · dsimp only [Finite] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        exact step_0 V (Or.inl (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr he)))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        exact step_1 V (Or.inr (Or.inl ha)) (Or.inr (Or.inr (Or.inl hb))) (Or.inr (Or.inr (Or.inr (Or.inl hc)))) (Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_2 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_3 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_4 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        exact step_5 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_6 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_7 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_8 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        exact step_9 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_10 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_11 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_12 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_13 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        exact step_14 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_15 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_16 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        exact step_17 V
    · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) _ _ _ _ _ (sb _ _ _ _ _ h)
    · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) _ _ _ _ _ (sc _ _ _ _ _ h)
    · exact liftStep E (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))) _ _ _ _ _ (se _ _ _ _ _ h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1
