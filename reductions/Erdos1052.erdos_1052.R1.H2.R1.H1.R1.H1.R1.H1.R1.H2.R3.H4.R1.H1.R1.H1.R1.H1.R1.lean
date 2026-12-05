import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1

/-!
# Branching reduction for the 17-branch in Erdős 1052

For the state `(l=48, b=17, c=0, D=65536, X={5,11,13,17})`, cutoff `z=44` yields three
eligible successors `19, 31, 43`. Rational charge bounds close the entire `43`-branch,
as well as `31 → 67`, `31 → 79`, `31 → 61 → 79`, and `31 → 61 → 103`, using 20 finite
witness states. Three surviving sub-branches remain:
`17 → 19` (`H1`), `17 → 31 → 43` (`H2`), and `17 → 31 → 61 → 67` (`H3`).
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

/-- The surviving sub-branch 17 → 19. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 47 19 0 262144 {11,13,17,19} ∧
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

/-- The surviving sub-branch 17 → 31 → 43. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 46 43 0 8388608 {5,13,17,31,43} ∧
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

/-- The surviving sub-branch 17 → 31 → 61 → 67. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 67 0 16777216 {5,11,13,61,67} ∧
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

lemma step_guard : True := trivial

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_0 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 47 19 0 262144 {11,13,17,19}) (hc1 : W 47 31 0 2097152 {5,11,13,17,31}) (hc2 : W 47 43 0 262144 {5,13,17,43}) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,13,17}:Finset ℕ),f); 2*K ≤ 65536 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((65536:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,13,17}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,13,17}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (17+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,13,17}:Finset ℕ),cost f) < 1-((65536:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 17 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 47 y (0-j.val) (65536*2^k.val) (insert y ({5,11,13,17} \ U)) := by
  refine Or.inr ⟨44,440,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/33:ℚ) else (2/439:ℚ)),(2/439:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=19 ∧ (0-j.val)=0 ∧ (65536*2^k.val)=262144 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17} \ U)={11,13,17,19}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=31 ∧ (0-j.val)=0 ∧ (65536*2^k.val)=2097152 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17} \ U)={5,11,13,17,31}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=43 ∧ (0-j.val)=0 ∧ (65536*2^k.val)=262144 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17} \ U)={5,13,17,43}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_1 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 46 43 0 8388608 {5,13,17,31,43}) (hc1 : W 46 61 0 4194304 {5,11,13,17,61}) (hc2 : W 46 67 0 8388608 {5,11,13,31,67}) (hc3 : W 46 79 0 33554432 {11,13,17,31,79}) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,13,17,31}:Finset ℕ),f); 2*K ≤ 2097152 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((2097152:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,13,17,31}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,13,17,31}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (31+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17,31}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,13,17,31}:Finset ℕ),cost f) < 1-((2097152:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17,31}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 31 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 46 y (0-j.val) (2097152*2^k.val) (insert y ({5,11,13,17,31} \ U)) := by
  refine Or.inr ⟨80,400,7,(fun f => if f=5 then (7/512:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/135:ℚ) else (2/399:ℚ)),(2/399:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=43 ∧ (0-j.val)=0 ∧ (2097152*2^k.val)=8388608 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,31} \ U)={5,13,17,31,43}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=61 ∧ (0-j.val)=0 ∧ (2097152*2^k.val)=4194304 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,31} \ U)={5,11,13,17,61}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=67 ∧ (0-j.val)=0 ∧ (2097152*2^k.val)=8388608 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,31} \ U)={5,11,13,31,67}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=79 ∧ (0-j.val)=0 ∧ (2097152*2^k.val)=33554432 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,31} \ U)={11,13,17,31,79}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
  · rw [h4, h1, h2, h3]; exact hc3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_2 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 67 0 16777216 {5,11,13,61,67}) (hc1 : W 45 79 0 67108864 {11,13,17,61,79}) (hc2 : W 45 103 0 33554432 {5,11,17,61,103}) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,13,17,61}:Finset ℕ),f); 2*K ≤ 4194304 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((4194304:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,13,17,61}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,13,17,61}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (61+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17,61}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,13,17,61}:Finset ℕ),cost f) < 1-((4194304:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,17,61}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 61 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (0-j.val) (4194304*2^k.val) (insert y ({5,11,13,17,61} \ U)) := by
  refine Or.inr ⟨104,416,7,(fun f => if f=5 then (57/4096:ℚ) else if f=17 then (1/135:ℚ) else (2/415:ℚ)),(2/415:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=67 ∧ (0-j.val)=0 ∧ (4194304*2^k.val)=16777216 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,61} \ U)={5,11,13,61,67}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=79 ∧ (0-j.val)=0 ∧ (4194304*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,61} \ U)={11,13,17,61,79}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (4194304*2^k.val)=33554432 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,17,61} \ U)={5,11,17,61,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
  · rw [h4, h1, h2, h3]; exact hc2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_3 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 103 0 536870912 {11,17,61,79,103}) (hc1 : W 44 127 0 8589934592 {11,13,17,61,79,127}) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,17,61,79}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,17,61,79}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,17,61,79}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (79+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,61,79}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,17,61,79}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,61,79}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 79 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (67108864*2^k.val) (insert y ({11,13,17,61,79} \ U)) := by
  refine Or.inr ⟨128,256,13,(fun f => if f=79 then (1/78:ℚ) else (2/255:ℚ)),(2/255:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (67108864*2^k.val)=536870912 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,17,61,79} \ U)={11,17,61,79,103}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (0-j.val)=0 ∧ (67108864*2^k.val)=8589934592 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,17,61,79} \ U)={11,13,17,61,79,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_4 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 43 127 0 68719476736 {11,17,61,79,103,127}) : let K : ℕ := 3^(0+1)*(∏f∈({11,17,61,79,103}:Finset ℕ),f); 2*K ≤ 536870912 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((536870912:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,17,61,79,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,17,61,79,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,79,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,17,61,79,103}:Finset ℕ),cost f) < 1-((536870912:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,79,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (536870912*2^k.val) (insert y ({11,17,61,79,103} \ U)) := by
  refine Or.inr ⟨128,512,13,(fun f => if f=17 then (1/135:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else (2/511:ℚ)),(2/511:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (0-j.val)=0 ∧ (536870912*2^k.val)=68719476736 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,17,61,79,103} \ U)={11,17,61,79,103,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_5 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 42 157 0 137438953472 {11,17,61,103,127,157}) : let K : ℕ := 3^(0+1)*(∏f∈({11,17,61,79,103,127}:Finset ℕ),f); 2*K ≤ 68719476736 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((68719476736:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,17,61,79,103,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,17,61,79,103,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,79,103,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,17,61,79,103,127}:Finset ℕ),cost f) < 1-((68719476736:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,79,103,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 42 y (0-j.val) (68719476736*2^k.val) (insert y ({11,17,61,79,103,127} \ U)) := by
  refine Or.inr ⟨158,632,13,(fun f => if f=17 then (1/135:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/315:ℚ) else (2/631:ℚ)),(2/631:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=157 ∧ (0-j.val)=0 ∧ (68719476736*2^k.val)=137438953472 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,17,61,79,103,127} \ U)={11,17,61,103,127,157}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_6 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 41 271 0 2199023255552 {11,61,103,127,157,271}) : let K : ℕ := 3^(0+1)*(∏f∈({11,17,61,103,127,157}:Finset ℕ),f); 2*K ≤ 137438953472 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((137438953472:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,17,61,103,127,157}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,17,61,103,127,157}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (157+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,103,127,157}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,17,61,103,127,157}:Finset ℕ),cost f) < 1-((137438953472:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,61,103,127,157}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 157 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 41 y (0-j.val) (137438953472*2^k.val) (insert y ({11,17,61,103,127,157} \ U)) := by
  refine Or.inr ⟨272,816,13,(fun f => if f=11 then (1/256:ℚ) else if f=61 then (1/243:ℚ) else if f=157 then (1/156:ℚ) else (2/815:ℚ)),(2/815:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=271 ∧ (0-j.val)=0 ∧ (137438953472*2^k.val)=2199023255552 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,17,61,103,127,157} \ U)={11,61,103,127,157,271}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_7 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 40 313 0 4398046511104 {11,61,103,127,271,313}) : let K : ℕ := 3^(0+1)*(∏f∈({11,61,103,127,157,271}:Finset ℕ),f); 2*K ≤ 2199023255552 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((2199023255552:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,61,103,127,157,271}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,61,103,127,157,271}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (271+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,61,103,127,157,271}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,61,103,127,157,271}:Finset ℕ),cost f) < 1-((2199023255552:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,61,103,127,157,271}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 271 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 40 y (0-j.val) (2199023255552*2^k.val) (insert y ({11,61,103,127,157,271} \ U)) := by
  refine Or.inr ⟨314,942,13,(fun f => if f=61 then (1/243:ℚ) else if f=103 then (1/411:ℚ) else if f=271 then (1/270:ℚ) else (2/941:ℚ)),(2/941:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=313 ∧ (0-j.val)=0 ∧ (2199023255552*2^k.val)=4398046511104 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,61,103,127,157,271} \ U)={11,61,103,127,271,313}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_8 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 39 487 0 35184372088832 {11,103,127,271,313,487}) : let K : ℕ := 3^(0+1)*(∏f∈({11,61,103,127,271,313}:Finset ℕ),f); 2*K ≤ 4398046511104 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((4398046511104:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,61,103,127,271,313}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,61,103,127,271,313}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (313+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,61,103,127,271,313}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,61,103,127,271,313}:Finset ℕ),cost f) < 1-((4398046511104:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,61,103,127,271,313}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 313 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 39 y (0-j.val) (4398046511104*2^k.val) (insert y ({11,61,103,127,271,313} \ U)) := by
  refine Or.inr ⟨488,976,13,(fun f => if f=103 then (1/411:ℚ) else if f=271 then (1/270:ℚ) else (2/975:ℚ)),(2/975:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=487 ∧ (0-j.val)=0 ∧ (4398046511104*2^k.val)=35184372088832 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,61,103,127,271,313} \ U)={11,103,127,271,313,487}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_9 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,103,127,271,313,487}:Finset ℕ),f); 2*K ≤ 35184372088832 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((35184372088832:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,103,127,271,313,487}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,103,127,271,313,487}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (487+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,103,127,271,313,487}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,103,127,271,313,487}:Finset ℕ),cost f) < 1-((35184372088832:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,103,127,271,313,487}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 487 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 38 y (0-j.val) (35184372088832*2^k.val) (insert y ({11,103,127,271,313,487} \ U)) := by
  refine Or.inr ⟨488,1464,13,(fun f => if f=103 then (1/411:ℚ) else if f=271 then (1/270:ℚ) else (2/1463:ℚ)),(2/1463:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_10 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,17,61,79,127}:Finset ℕ),f); 2*K ≤ 8589934592 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((8589934592:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,17,61,79,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,17,61,79,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,61,79,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,17,61,79,127}:Finset ℕ),cost f) < 1-((8589934592:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,61,79,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (8589934592*2^k.val) (insert y ({11,13,17,61,79,127} \ U)) := by
  refine Or.inr ⟨128,512,13,(fun f => if f=17 then (1/135:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else (2/511:ℚ)),(2/511:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_11 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 109 0 67108864 {17,61,103,109}) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,17,61,103}:Finset ℕ),f); 2*K ≤ 33554432 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((33554432:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,17,61,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,17,61,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,17,61,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,17,61,103}:Finset ℕ),cost f) < 1-((33554432:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,17,61,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (33554432*2^k.val) (insert y ({5,11,17,61,103} \ U)) := by
  refine Or.inr ⟨110,440,7,(fun f => if f=17 then (1/135:ℚ) else (2/439:ℚ)),(2/439:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=109 ∧ (0-j.val)=0 ∧ (33554432*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,17,61,103} \ U)={17,61,103,109}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_12 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({17,61,103,109}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({17,61,103,109}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({17,61,103,109}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (109+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({17,61,103,109}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({17,61,103,109}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({17,61,103,109}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 109 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (67108864*2^k.val) (insert y ({17,61,103,109} \ U)) := by
  refine Or.inr ⟨110,660,7,(fun f => if f=17 then (1/135:ℚ) else if f=61 then (1/243:ℚ) else (2/659:ℚ)),(2/659:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_13 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 79 0 134217728 {11,13,31,67,79}) (hc1 : W 45 103 0 67108864 {5,11,31,67,103}) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,13,31,67}:Finset ℕ),f); 2*K ≤ 8388608 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((8388608:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,13,31,67}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,13,31,67}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (67+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,31,67}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,13,31,67}:Finset ℕ),cost f) < 1-((8388608:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,13,31,67}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 67 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (0-j.val) (8388608*2^k.val) (insert y ({5,11,13,31,67} \ U)) := by
  refine Or.inr ⟨104,416,7,(fun f => if f=5 then (1/64:ℚ) else (2/415:ℚ)),(2/415:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=79 ∧ (0-j.val)=0 ∧ (8388608*2^k.val)=134217728 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,31,67} \ U)={11,13,31,67,79}) ∨ (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (8388608*2^k.val)=67108864 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,11,13,31,67} \ U)={5,11,31,67,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h4, h1, h2, h3]; exact hc0
  · rw [h4, h1, h2, h3]; exact hc1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_14 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 103 0 1073741824 {11,31,67,79,103}) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,31,67,79}:Finset ℕ),f); 2*K ≤ 134217728 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((134217728:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,31,67,79}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,31,67,79}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (79+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,31,67,79}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,31,67,79}:Finset ℕ),cost f) < 1-((134217728:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,31,67,79}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 79 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (134217728*2^k.val) (insert y ({11,13,31,67,79} \ U)) := by
  refine Or.inr ⟨104,832,7,(fun f => if f=79 then (1/78:ℚ) else (2/831:ℚ)),(2/831:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (134217728*2^k.val)=1073741824 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,31,67,79} \ U)={11,31,67,79,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_15 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 43 127 0 137438953472 {11,31,67,79,103,127}) : let K : ℕ := 3^(0+1)*(∏f∈({11,31,67,79,103}:Finset ℕ),f); 2*K ≤ 1073741824 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((1073741824:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,31,67,79,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,31,67,79,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,31,67,79,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,31,67,79,103}:Finset ℕ),cost f) < 1-((1073741824:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,31,67,79,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (1073741824*2^k.val) (insert y ({11,31,67,79,103} \ U)) := by
  refine Or.inr ⟨128,384,13,(fun f => if f=79 then (1/78:ℚ) else (2/383:ℚ)),(2/383:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (0-j.val)=0 ∧ (1073741824*2^k.val)=137438953472 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,31,67,79,103} \ U)={11,31,67,79,103,127}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_16 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,31,67,79,103,127}:Finset ℕ),f); 2*K ≤ 137438953472 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((137438953472:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,31,67,79,103,127}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,31,67,79,103,127}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (127+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,31,67,79,103,127}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,31,67,79,103,127}:Finset ℕ),cost f) < 1-((137438953472:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,31,67,79,103,127}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 127 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 42 y (0-j.val) (137438953472*2^k.val) (insert y ({11,31,67,79,103,127} \ U)) := by
  refine Or.inr ⟨128,640,13,(fun f => if f=79 then (1/78:ℚ) else (2/639:ℚ)),(2/639:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_17 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({5,11,31,67,103}:Finset ℕ),f); 2*K ≤ 67108864 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((67108864:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,11,31,67,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,11,31,67,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,31,67,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,11,31,67,103}:Finset ℕ),cost f) < 1-((67108864:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,11,31,67,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (67108864*2^k.val) (insert y ({5,11,31,67,103} \ U)) := by
  refine Or.inr ⟨104,624,7,(fun f => if f=5 then (63/4096:ℚ) else (2/623:ℚ)),(2/623:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_18 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 103 0 268435456 {11,17,31,79,103}) : let K : ℕ := 3^(0+1)*(∏f∈({11,13,17,31,79}:Finset ℕ),f); 2*K ≤ 33554432 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((33554432:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,13,17,31,79}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,13,17,31,79}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (79+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,31,79}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,13,17,31,79}:Finset ℕ),cost f) < 1-((33554432:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,13,17,31,79}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 79 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (0-j.val) (33554432*2^k.val) (insert y ({11,13,17,31,79} \ U)) := by
  refine Or.inr ⟨104,416,7,(fun f => if f=17 then (1/135:ℚ) else if f=79 then (1/78:ℚ) else (2/415:ℚ)),(2/415:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (33554432*2^k.val)=268435456 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({11,13,17,31,79} \ U)={11,17,31,79,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_19 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({11,17,31,79,103}:Finset ℕ),f); 2*K ≤ 268435456 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((268435456:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({11,17,31,79,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({11,17,31,79,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,31,79,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({11,17,31,79,103}:Finset ℕ),cost f) < 1-((268435456:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({11,17,31,79,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (268435456*2^k.val) (insert y ({11,17,31,79,103} \ U)) := by
  refine Or.inr ⟨104,624,7,(fun f => if f=17 then (1/135:ℚ) else if f=79 then (1/78:ℚ) else (2/623:ℚ)),(2/623:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_20 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 46 67 0 1048576 {5,13,43,67}) : let K : ℕ := 3^(0+1)*(∏f∈({5,13,17,43}:Finset ℕ),f); 2*K ≤ 262144 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((262144:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,13,17,43}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,13,17,43}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (43+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,13,17,43}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,13,17,43}:Finset ℕ),cost f) < 1-((262144:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,13,17,43}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 43 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 46 y (0-j.val) (262144*2^k.val) (insert y ({5,13,17,43} \ U)) := by
  refine Or.inr ⟨68,340,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/135:ℚ) else (2/339:ℚ)),(2/339:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=67 ∧ (0-j.val)=0 ∧ (262144*2^k.val)=1048576 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,13,17,43} \ U)={5,13,43,67}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_21 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 45 79 0 16777216 {13,43,67,79}) : let K : ℕ := 3^(0+1)*(∏f∈({5,13,43,67}:Finset ℕ),f); 2*K ≤ 1048576 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((1048576:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({5,13,43,67}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({5,13,43,67}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (67+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,13,43,67}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({5,13,43,67}:Finset ℕ),cost f) < 1-((1048576:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({5,13,43,67}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 67 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 45 y (0-j.val) (1048576*2^k.val) (insert y ({5,13,43,67} \ U)) := by
  refine Or.inr ⟨80,240,7,(fun f => if f=13 then (1/51:ℚ) else (2/239:ℚ)),(2/239:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=79 ∧ (0-j.val)=0 ∧ (1048576*2^k.val)=16777216 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({5,13,43,67} \ U)={13,43,67,79}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_22 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) (hc0 : W 44 103 0 134217728 {43,67,79,103}) : let K : ℕ := 3^(0+1)*(∏f∈({13,43,67,79}:Finset ℕ),f); 2*K ≤ 16777216 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((16777216:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({13,43,67,79}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({13,43,67,79}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (79+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({13,43,67,79}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({13,43,67,79}:Finset ℕ),cost f) < 1-((16777216:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({13,43,67,79}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 79 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 44 y (0-j.val) (16777216*2^k.val) (insert y ({13,43,67,79} \ U)) := by
  refine Or.inr ⟨104,312,7,(fun f => if f=79 then (1/78:ℚ) else (2/311:ℚ)),(2/311:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn
  have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (0-j.val)=0 ∧ (16777216*2^k.val)=134217728 ∧ insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,67,79} \ U)={43,67,79,103}) := by revert k j U hU hk hlo hhi hy hn; decide +kernel
  rcases hmem with ⟨h1, h2, h3, h4⟩; rw [h4, h1, h2, h3]; exact hc0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
lemma step_23 (W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop) : let K : ℕ := 3^(0+1)*(∏f∈({43,67,79,103}:Finset ℕ),f); 2*K ≤ 134217728 ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ, 2 ≤ e ∧ 2 ≤ H ∧ ((134217728:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈({43,67,79,103}:Finset ℕ), 2/((H:ℚ)-1) ≤ cost f) ∧ (∀ k : Fin e, let q:=2^k.val-1; q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧ (∀ j : Fin (0+2), ∀ U∈({43,67,79,103}:Finset ℕ).powerset, let q:=2^1*3^j.val*(∏f∈U,f)-1; 1 ≤ j.val → min (103+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧ (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({43,67,79,103}:Finset ℕ).powerset, let q:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+((0:ℚ)*rate+∑f∈({43,67,79,103}:Finset ℕ),cost f) < 1-((134217728:ℚ)/K)/2-1/(2:ℚ)^100 ∧ ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (0+1), ∀ U∈({43,67,79,103}:Finset ℕ).powerset, let y:=2^k.val*3^j.val*(∏f∈U,f)-1; 1 ≤ k.val → 103 < y → y < z → y.Prime → y∉({23,137,547}:Finset ℕ) → W 43 y (0-j.val) (134217728*2^k.val) (insert y ({43,67,79,103} \ U)) := by
  refine Or.inr ⟨104,520,7,(fun f => if f=79 then (1/78:ℚ) else (2/519:ℚ)),(2/519:ℚ),by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro k j U hU; dsimp only; intro hk hlo hhi hy hn; omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1.H1 := by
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
  change (∃ W : Family, W 47 19 0 262144 {11,13,17,19} ∧ valid W) →
    (∃ W : Family, W 46 43 0 8388608 {5,13,17,31,43} ∧ valid W) →
    (∃ W : Family, W 45 67 0 16777216 {5,11,13,61,67} ∧ valid W) →
    (∃ W : Family, W 48 17 0 65536 {5,11,13,17} ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩
  let Finite : Family := fun l b c D X =>
    (l=48 ∧ b=17 ∧ c=0 ∧ D=65536 ∧ X={5,11,13,17}) ∨
    (l=47 ∧ b=31 ∧ c=0 ∧ D=2097152 ∧ X={5,11,13,17,31}) ∨
    (l=46 ∧ b=61 ∧ c=0 ∧ D=4194304 ∧ X={5,11,13,17,61}) ∨
    (l=45 ∧ b=79 ∧ c=0 ∧ D=67108864 ∧ X={11,13,17,61,79}) ∨
    (l=44 ∧ b=103 ∧ c=0 ∧ D=536870912 ∧ X={11,17,61,79,103}) ∨
    (l=43 ∧ b=127 ∧ c=0 ∧ D=68719476736 ∧ X={11,17,61,79,103,127}) ∨
    (l=42 ∧ b=157 ∧ c=0 ∧ D=137438953472 ∧ X={11,17,61,103,127,157}) ∨
    (l=41 ∧ b=271 ∧ c=0 ∧ D=2199023255552 ∧ X={11,61,103,127,157,271}) ∨
    (l=40 ∧ b=313 ∧ c=0 ∧ D=4398046511104 ∧ X={11,61,103,127,271,313}) ∨
    (l=39 ∧ b=487 ∧ c=0 ∧ D=35184372088832 ∧ X={11,103,127,271,313,487}) ∨
    (l=44 ∧ b=127 ∧ c=0 ∧ D=8589934592 ∧ X={11,13,17,61,79,127}) ∨
    (l=45 ∧ b=103 ∧ c=0 ∧ D=33554432 ∧ X={5,11,17,61,103}) ∨
    (l=44 ∧ b=109 ∧ c=0 ∧ D=67108864 ∧ X={17,61,103,109}) ∨
    (l=46 ∧ b=67 ∧ c=0 ∧ D=8388608 ∧ X={5,11,13,31,67}) ∨
    (l=45 ∧ b=79 ∧ c=0 ∧ D=134217728 ∧ X={11,13,31,67,79}) ∨
    (l=44 ∧ b=103 ∧ c=0 ∧ D=1073741824 ∧ X={11,31,67,79,103}) ∨
    (l=43 ∧ b=127 ∧ c=0 ∧ D=137438953472 ∧ X={11,31,67,79,103,127}) ∨
    (l=45 ∧ b=103 ∧ c=0 ∧ D=67108864 ∧ X={5,11,31,67,103}) ∨
    (l=46 ∧ b=79 ∧ c=0 ∧ D=33554432 ∧ X={11,13,17,31,79}) ∨
    (l=45 ∧ b=103 ∧ c=0 ∧ D=268435456 ∧ X={11,17,31,79,103}) ∨
    (l=47 ∧ b=43 ∧ c=0 ∧ D=262144 ∧ X={5,13,17,43}) ∨
    (l=46 ∧ b=67 ∧ c=0 ∧ D=1048576 ∧ X={5,13,43,67}) ∨
    (l=45 ∧ b=79 ∧ c=0 ∧ D=16777216 ∧ X={13,43,67,79}) ∨
    (l=44 ∧ b=103 ∧ c=0 ∧ D=134217728 ∧ X={43,67,79,103})
  let V : Family := fun l b c D X => Finite l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X
  have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU; dsimp only; intro hk hlo hhi hy hn
      exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  refine ⟨V, Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩), ?_, ?_⟩
  · intro b c D X h
    rcases h with h | h | h | h
    · simp [Finite] at h
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
    · exact zc _ _ _ _ h
  · intro l b c D X h
    rcases h with h | h | h | h
    · dsimp only [Finite] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        exact step_0 V (Or.inr (Or.inl ha)) (Or.inl (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        exact step_1 V (Or.inr (Or.inr (Or.inl hb))) (Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_2 V (Or.inr (Or.inr (Or.inr hc))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_3 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_4 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        exact step_5 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 41 := by omega
        exact step_6 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 40 := by omega
        exact step_7 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 39 := by omega
        exact step_8 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 38 := by omega
        exact step_9 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_10 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_11 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_12 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_13 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_14 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_15 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        exact step_16 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_17 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_18 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_19 V
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        exact step_20 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        exact step_21 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        exact step_22 V (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))))))))))))))))))
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        exact step_23 V
    · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) _ _ _ _ _ (sb _ _ _ _ _ h)
    · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr h))) _ _ _ _ _ (sc _ _ _ _ _ h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1
