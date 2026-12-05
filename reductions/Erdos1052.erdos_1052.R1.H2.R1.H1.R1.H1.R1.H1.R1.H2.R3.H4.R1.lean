import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1

/-- The remaining subtree rooted at the endpoint set {5,7,11}. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 50 11 2 16384 {5,7,11} ∧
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

/-- The remaining subtree rooted at the endpoint set {5,13}. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 50 13 3 8192 {5,13} ∧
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 8192 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H4 := by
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
  change (∃ W : Family, W 50 11 2 16384 {5,7,11} ∧ valid W) →
    (∃ W : Family, W 50 13 3 8192 {5,13} ∧ valid W) →
    (∃ W : Family, W 53 3 4 256 ∅ ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩
  let Small : Family := fun l b c D X =>
    (l=53 ∧ b=3 ∧ c=4 ∧ D=256 ∧ X=∅) ∨
    (l=52 ∧ b=5 ∧ c=3 ∧ D=512 ∧ X={5}) ∨
    (l=51 ∧ b=7 ∧ c=3 ∧ D=4096 ∧ X={5,7}) ∨
    (l=50 ∧ b=17 ∧ c=1 ∧ D=8192 ∧ X={5,7,17}) ∨
    (l=49 ∧ b=19 ∧ c=1 ∧ D=32768 ∧ X={7,17,19}) ∨
    (l=48 ∧ b=31 ∧ c=1 ∧ D=1048576 ∧ X={7,17,19,31}) ∨
    (l=47 ∧ b=37 ∧ c=1 ∧ D=2097152 ∧ X={7,17,31,37}) ∨
    (l=46 ∧ b=41 ∧ c=0 ∧ D=4194304 ∧ X={17,31,37,41}) ∨
    (l=46 ∧ b=47 ∧ c=0 ∧ D=33554432 ∧ X={7,17,31,37,47}) ∨
    (l=49 ∧ b=29 ∧ c=0 ∧ D=16384 ∧ X={7,17,29}) ∨
    (l=50 ∧ b=19 ∧ c=3 ∧ D=16384 ∧ X={7,19}) ∨
    (l=49 ∧ b=31 ∧ c=3 ∧ D=524288 ∧ X={7,19,31}) ∨
    (l=48 ∧ b=37 ∧ c=3 ∧ D=1048576 ∧ X={7,31,37}) ∨
    (l=47 ∧ b=41 ∧ c=2 ∧ D=2097152 ∧ X={31,37,41}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=33554432 ∧ X={31,37,41,47}) ∨
    (l=47 ∧ b=47 ∧ c=2 ∧ D=16777216 ∧ X={7,31,37,47}) ∨
    (l=50 ∧ b=29 ∧ c=2 ∧ D=8192 ∧ X={7,29}) ∨
    (l=51 ∧ b=11 ∧ c=2 ∧ D=2048 ∧ X={5,11}) ∨
    (l=50 ∧ b=17 ∧ c=0 ∧ D=4096 ∧ X={5,11,17}) ∨
    (l=49 ∧ b=19 ∧ c=0 ∧ D=16384 ∧ X={11,17,19}) ∨
    (l=50 ∧ b=19 ∧ c=2 ∧ D=8192 ∧ X={11,19}) ∨
    (l=49 ∧ b=31 ∧ c=2 ∧ D=262144 ∧ X={11,19,31}) ∨
    (l=50 ∧ b=29 ∧ c=1 ∧ D=4096 ∧ X={11,29}) ∨
    (l=51 ∧ b=17 ∧ c=1 ∧ D=1024 ∧ X={5,17}) ∨
    (l=51 ∧ b=19 ∧ c=3 ∧ D=2048 ∧ X={19}) ∨
    (l=50 ∧ b=31 ∧ c=3 ∧ D=65536 ∧ X={19,31}) ∨
    (l=51 ∧ b=29 ∧ c=2 ∧ D=1024 ∧ X={29}) ∨
    (l=52 ∧ b=7 ∧ c=4 ∧ D=2048 ∧ X={7}) ∨
    (l=51 ∧ b=11 ∧ c=3 ∧ D=8192 ∧ X={7,11}) ∨
    (l=50 ∧ b=13 ∧ c=3 ∧ D=16384 ∧ X={11,13}) ∨
    (l=49 ∧ b=17 ∧ c=1 ∧ D=32768 ∧ X={11,13,17}) ∨
    (l=48 ∧ b=31 ∧ c=1 ∧ D=1048576 ∧ X={11,13,17,31}) ∨
    (l=49 ∧ b=31 ∧ c=3 ∧ D=524288 ∧ X={11,13,31}) ∨
    (l=50 ∧ b=17 ∧ c=1 ∧ D=16384 ∧ X={7,11,17}) ∨
    (l=50 ∧ b=31 ∧ c=3 ∧ D=262144 ∧ X={7,11,31}) ∨
    (l=51 ∧ b=13 ∧ c=4 ∧ D=4096 ∧ X={13}) ∨
    (l=50 ∧ b=17 ∧ c=2 ∧ D=8192 ∧ X={13,17}) ∨
    (l=49 ∧ b=31 ∧ c=2 ∧ D=262144 ∧ X={13,17,31}) ∨
    (l=50 ∧ b=31 ∧ c=4 ∧ D=131072 ∧ X={13,31}) ∨
    (l=51 ∧ b=17 ∧ c=2 ∧ D=4096 ∧ X={7,17}) ∨
    (l=51 ∧ b=31 ∧ c=4 ∧ D=65536 ∧ X={7,31}) ∨
    (l=52 ∧ b=11 ∧ c=3 ∧ D=1024 ∧ X={11})
  let Cover : Family := fun l b c D X =>
    Small l b c D X ∨ (l=50 ∧ b=11 ∧ c=2 ∧ D=16384 ∧ X={5,7,11}) ∨ (l=50 ∧ b=13 ∧ c=3 ∧ D=8192 ∧ X={5,13})
  let V : Family := fun l b c D X => Small l b c D X ∨ A l b c D X ∨ B l b c D X
  have coverInc (l b c D : ℕ) (X : Finset ℕ) (h : Cover l b c D X) : V l b c D X := by
    rcases h with h | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb)
  have incA (l b c D : ℕ) (X : Finset ℕ) (h : A l b c D X) : V l b c D X :=
    Or.inr (Or.inl h)
  have incB (l b c D : ℕ) (X : Finset ℕ) (h : B l b c D X) : V l b c D X :=
    Or.inr (Or.inr h)
  have liftStep (W : Family) (inc : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hy hn
      exact inc _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  have smallStep (l b c D : ℕ) (X : Finset ℕ) (h : Small (l+1) b c D X) : step Cover l b c D X := by
    dsimp only [Small] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 52 := by omega
      refine Or.inr ⟨12,170,5,(fun _ => (0:ℚ)),(1/11:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 51 := by omega
      refine Or.inr ⟨30,218,5,(fun _ => (1/39:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨30,325,5,(fun f => if f=5 then (1/39:ℚ) else (1/111:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨30,341,5,(fun f => if f=5 then (1/39:ℚ) else if f=7 then (1/111:ℚ) else (1/33:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨32,411,7,(fun f => if f=7 then (1/111:ℚ) else if f=17 then (1/33:ℚ) else (1/18:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨38,533,7,(fun f => if f=7 then (1/111:ℚ) else if f=17 then (1/33:ℚ) else if f=19 then (1/75:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨48,615,7,(fun f => if f=7 then (8/577:ℚ) else if f=17 then (1/33:ℚ) else if f=31 then (1/30:ℚ) else (1/36:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨42,637,7,(fun f => if f=17 then (1/33:ℚ) else if f=31 then (1/30:ℚ) else if f=37 then (1/36:ℚ) else (1/81:ℚ)),(1/317:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨48,702,7,(fun f => if f=7 then (1/111:ℚ) else if f=17 then (1/33:ℚ) else if f=31 then (1/30:ℚ) else if f=37 then (1/36:ℚ) else (1/350:ℚ)),(1/350:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨30,336,5,(fun f => if f=7 then (1/111:ℚ) else if f=17 then (1/33:ℚ) else (2/335:ℚ)),(2/335:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,376,7,(fun f => if f=7 then (1/111:ℚ) else (1/18:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨38,466,7,(fun f => if f=7 then (1/111:ℚ) else if f=19 then (1/75:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨48,516,7,(fun f => if f=7 then (8/791:ℚ) else if f=31 then (1/30:ℚ) else (1/36:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨48,517,7,(fun f => if f=31 then (1/30:ℚ) else if f=37 then (1/36:ℚ) else (1/81:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 45 := by omega
      refine Or.inr ⟨48,575,7,(fun f => if f=31 then (1/30:ℚ) else if f=37 then (1/36:ℚ) else if f=41 then (1/81:ℚ) else (1/287:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 46 := by omega
      refine Or.inr ⟨48,566,7,(fun f => if f=7 then (8/791:ℚ) else if f=31 then (1/30:ℚ) else if f=37 then (1/36:ℚ) else (1/282:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨30,317,5,(fun f => if f=7 then (1/111:ℚ) else (1/158:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨30,258,5,(fun f => if f=5 then (1/39:ℚ) else (1/21:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨20,260,5,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (1/21:ℚ) else (1/33:ℚ)),(2/259:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨20,303,5,(fun f => if f=11 then (1/21:ℚ) else if f=17 then (1/33:ℚ) else (1/18:ℚ)),(1/151:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,292,7,(fun f => if f=11 then (1/21:ℚ) else (1/18:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨32,359,7,(fun f => if f=11 then (1/21:ℚ) else if f=19 then (1/18:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨30,245,5,(fun f => if f=11 then (1/21:ℚ) else (1/122:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨18,212,5,(fun f => if f=5 then (1/9:ℚ) else (1/33:ℚ)),(1/11:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨32,240,7,(fun _ => (1/18:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,288,7,(fun f => if f=19 then (1/18:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨30,203,5,(fun _ => (1/101:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 51 := by omega
      refine Or.inr ⟨32,227,7,(fun _ => (1/111:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨32,263,7,(fun f => if f=7 then (1/111:ℚ) else (1/21:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,308,7,(fun f => if f=11 then (1/21:ℚ) else (1/51:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨32,319,7,(fun f => if f=11 then (1/21:ℚ) else if f=13 then (1/51:ℚ) else (1/33:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 47 := by omega
      refine Or.inr ⟨32,397,7,(fun f => if f=11 then (1/21:ℚ) else if f=13 then (1/51:ℚ) else if f=17 then (1/33:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨32,371,7,(fun f => if f=11 then (1/21:ℚ) else if f=13 then (1/51:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨18,263,5,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (1/21:ℚ) else (1/33:ℚ)),(1/11:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,311,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (1/21:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨32,256,7,(fun _ => (1/51:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,256,7,(fun f => if f=13 then (1/51:ℚ) else (1/33:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 48 := by omega
      refine Or.inr ⟨32,309,7,(fun f => if f=13 then (1/51:ℚ) else if f=17 then (1/33:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,303,7,(fun f => if f=13 then (1/51:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨18,221,5,(fun f => if f=7 then (1/110:ℚ) else (1/33:ℚ)),(1/11:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 50 := by omega
      refine Or.inr ⟨32,265,7,(fun f => if f=7 then (1/111:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
    · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 51 := by omega
      refine Or.inr ⟨12,189,5,(fun _ => (1/21:ℚ)),(1/11:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals (try dsimp only [v, Cover, Small]) <;> decide +kernel
  refine ⟨V,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩),?_,?_⟩
  · intro b c D X h
    rcases h with h | h | h
    · simp [Small] at h
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
  · intro l b c D X h
    rcases h with h | h | h
    · exact liftStep Cover coverInc _ _ _ _ _ (smallStep _ _ _ _ _ h)
    · exact liftStep A incA _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B incB _ _ _ _ _ (sb _ _ _ _ _ h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1
