import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1

/-!
# The five successors of the {5, 7, 11} endpoint in Erdős 1052

At cutoff 32 the next eligible prime is 13, 17, 19, 29, or 31. Explicit
rational charge bounds close the complete subtrees starting at 19, 29, and 31.
The remaining two hypotheses start with the updated endpoints after 13 and 17.

The certificate definition and union-of-witnesses argument follow NHLOCAL’s
parent reduction. The 59 states and their rational witnesses below were obtained
by a new finite search. Lean checks every inequality and successor.
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1

/-- The successor 13 replaces the endpoint 7. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 49 13 2 32768 {5,11,13} ∧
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

/-- The successor 17 exhausts both remaining factors of three. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 49 17 0 32768 {5,7,11,17} ∧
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

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
/-- Complete certificates for the three successors 19, 29, and 31 of the {5,7,11} state. -/
theorem closed_successors :
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 49 19 2 65536 {7,11,19} ∧ W 49 29 1 32768 {7,11,29} ∧ W 49 31 2 524288 {5,7,11,31} ∧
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
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U)) := by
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
  change ∃ W : Family, W 49 19 2 65536 {7,11,19} ∧ W 49 29 1 32768 {7,11,29} ∧ W 49 31 2 524288 {5,7,11,31} ∧ valid W
  let Small : Family := fun l b c D X =>
    (l=47 ∧ b=43 ∧ c=1 ∧ D=4194304 ∧ X={5,31,41,43}) ∨
    (l=48 ∧ b=41 ∧ c=1 ∧ D=1048576 ∧ X={5,11,31,41}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=33554432 ∧ X={5,7,31,43,47}) ∨
    (l=48 ∧ b=43 ∧ c=2 ∧ D=2097152 ∧ X={5,7,31,43}) ∨
    (l=49 ∧ b=31 ∧ c=2 ∧ D=524288 ∧ X={5,7,11,31}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=33554432 ∧ X={7,11,19,31,47}) ∨
    (l=46 ∧ b=47 ∧ c=0 ∧ D=67108864 ∧ X={11,19,31,41,47}) ∨
    (l=44 ∧ b=61 ∧ c=0 ∧ D=536870912 ∧ X={19,41,43,47,61}) ∨
    (l=45 ∧ b=47 ∧ c=0 ∧ D=268435456 ∧ X={19,31,41,43,47}) ∨
    (l=46 ∧ b=43 ∧ c=1 ∧ D=16777216 ∧ X={19,31,41,43}) ∨
    (l=47 ∧ b=41 ∧ c=1 ∧ D=4194304 ∧ X={11,19,31,41}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=134217728 ∧ X={7,19,31,43,47}) ∨
    (l=47 ∧ b=43 ∧ c=2 ∧ D=8388608 ∧ X={7,19,31,43}) ∨
    (l=45 ∧ b=61 ∧ c=1 ∧ D=134217728 ∧ X={7,11,37,47,61}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=67108864 ∧ X={7,11,31,37,47}) ∨
    (l=43 ∧ b=73 ∧ c=0 ∧ D=536870912 ∧ X={11,41,47,61,73}) ∨
    (l=44 ∧ b=61 ∧ c=0 ∧ D=268435456 ∧ X={11,37,41,47,61}) ∨
    (l=45 ∧ b=47 ∧ c=0 ∧ D=134217728 ∧ X={11,31,37,41,47}) ∨
    (l=42 ∧ b=127 ∧ c=0 ∧ D=137438953472 ∧ X={37,41,43,47,61,127}) ∨
    (l=41 ∧ b=127 ∧ c=0 ∧ D=274877906944 ∧ X={41,43,47,61,73,127}) ∨
    (l=42 ∧ b=73 ∧ c=0 ∧ D=2147483648 ∧ X={41,43,47,61,73}) ∨
    (l=43 ∧ b=61 ∧ c=0 ∧ D=1073741824 ∧ X={37,41,43,47,61}) ∨
    (l=43 ∧ b=73 ∧ c=0 ∧ D=1073741824 ∧ X={31,41,43,47,73}) ∨
    (l=44 ∧ b=47 ∧ c=0 ∧ D=536870912 ∧ X={31,37,41,43,47}) ∨
    (l=42 ∧ b=127 ∧ c=1 ∧ D=17179869184 ∧ X={41,43,61,73,127}) ∨
    (l=43 ∧ b=73 ∧ c=1 ∧ D=134217728 ∧ X={41,43,61,73}) ∨
    (l=44 ∧ b=61 ∧ c=1 ∧ D=67108864 ∧ X={37,41,43,61}) ∨
    (l=44 ∧ b=73 ∧ c=1 ∧ D=67108864 ∧ X={31,41,43,73}) ∨
    (l=45 ∧ b=43 ∧ c=1 ∧ D=33554432 ∧ X={31,37,41,43}) ∨
    (l=45 ∧ b=61 ∧ c=1 ∧ D=16777216 ∧ X={11,37,41,61}) ∨
    (l=46 ∧ b=41 ∧ c=1 ∧ D=8388608 ∧ X={11,31,37,41}) ∨
    (l=42 ∧ b=83 ∧ c=0 ∧ D=4294967296 ∧ X={43,47,61,73,83}) ∨
    (l=43 ∧ b=73 ∧ c=1 ∧ D=1073741824 ∧ X={7,43,47,61,73}) ∨
    (l=44 ∧ b=61 ∧ c=1 ∧ D=536870912 ∧ X={7,37,43,47,61}) ∨
    (l=44 ∧ b=73 ∧ c=1 ∧ D=536870912 ∧ X={7,31,43,47,73}) ∨
    (l=45 ∧ b=47 ∧ c=1 ∧ D=268435456 ∧ X={7,31,37,43,47}) ∨
    (l=43 ∧ b=73 ∧ c=0 ∧ D=536870912 ∧ X={7,43,61,71,73}) ∨
    (l=44 ∧ b=71 ∧ c=0 ∧ D=268435456 ∧ X={7,37,43,61,71}) ∨
    (l=44 ∧ b=73 ∧ c=2 ∧ D=67108864 ∧ X={7,43,61,73}) ∨
    (l=45 ∧ b=61 ∧ c=2 ∧ D=33554432 ∧ X={7,37,43,61}) ∨
    (l=46 ∧ b=43 ∧ c=2 ∧ D=16777216 ∧ X={7,31,37,43}) ∨
    (l=46 ∧ b=61 ∧ c=2 ∧ D=8388608 ∧ X={7,11,37,61}) ∨
    (l=47 ∧ b=37 ∧ c=2 ∧ D=4194304 ∧ X={7,11,31,37}) ∨
    (l=48 ∧ b=31 ∧ c=2 ∧ D=2097152 ∧ X={7,11,19,31}) ∨
    (l=48 ∧ b=41 ∧ c=1 ∧ D=131072 ∧ X={11,19,41}) ∨
    (l=48 ∧ b=43 ∧ c=2 ∧ D=262144 ∧ X={7,19,43}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=2097152 ∧ X={7,11,37,47}) ∨
    (l=45 ∧ b=47 ∧ c=0 ∧ D=16777216 ∧ X={37,41,43,47}) ∨
    (l=46 ∧ b=43 ∧ c=1 ∧ D=1048576 ∧ X={37,41,43}) ∨
    (l=47 ∧ b=41 ∧ c=1 ∧ D=262144 ∧ X={11,37,41}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=8388608 ∧ X={7,37,43,47}) ∨
    (l=47 ∧ b=43 ∧ c=2 ∧ D=524288 ∧ X={7,37,43}) ∨
    (l=48 ∧ b=37 ∧ c=2 ∧ D=131072 ∧ X={7,11,37}) ∨
    (l=49 ∧ b=19 ∧ c=2 ∧ D=65536 ∧ X={7,11,19}) ∨
    (l=47 ∧ b=41 ∧ c=0 ∧ D=2097152 ∧ X={11,29,31,41}) ∨
    (l=47 ∧ b=43 ∧ c=1 ∧ D=4194304 ∧ X={7,29,31,43}) ∨
    (l=48 ∧ b=31 ∧ c=1 ∧ D=1048576 ∧ X={7,11,29,31}) ∨
    (l=49 ∧ b=29 ∧ c=1 ∧ D=32768 ∧ X={7,11,29})
  refine ⟨Small, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Small]
    decide +kernel
  · dsimp only [Small]
    decide +kernel
  · dsimp only [Small]
    decide +kernel
  · intro b c D X h
    simp [Small] at h
  intro l b c D X h
  dsimp only [Small] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨44,286,7,(fun f => if f=5 then (1/39:ℚ) else if f=31 then (1/30:ℚ) else if f=41 then (1/81:ℚ) else (2/285:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨44,253,7,(fun f => if f=5 then (1/39:ℚ) else if f=11 then (1/126:ℚ) else if f=31 then (1/30:ℚ) else (1/81:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,327,7,(fun f => if f=5 then (1/39:ℚ) else if f=7 then (1/111:ℚ) else if f=31 then (1/30:ℚ) else if f=43 then (1/163:ℚ) else (1/163:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨48,293,7,(fun f => if f=5 then (1/39:ℚ) else if f=7 then (29/2870:ℚ) else if f=31 then (1/30:ℚ) else (1/146:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 48 := by omega
    refine Or.inr ⟨44,263,7,(fun f => if f=5 then (1/39:ℚ) else if f=7 then (1/111:ℚ) else if f=11 then (1/131:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,391,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (1/195:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else (1/195:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨48,404,7,(fun f => if f=11 then (2/403:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else if f=41 then (1/81:ℚ) else (2/403:ℚ)),(2/403:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨62,616,7,(fun f => if f=19 then (1/75:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (2/615:ℚ) else if f=47 then (2/615:ℚ) else (1/243:ℚ)),(2/615:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨62,505,7,(fun f => if f=19 then (1/75:ℚ) else if f=31 then (1/252:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (1/252:ℚ) else (1/252:ℚ)),(1/252:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨48,411,7,(fun f => if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else if f=41 then (1/81:ℚ) else (1/205:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,343,7,(fun f => if f=11 then (1/171:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else (1/81:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨48,467,7,(fun f => if f=7 then (1/111:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else if f=43 then (1/233:ℚ) else (1/233:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,396,7,(fun f => if f=7 then (29/2870:ℚ) else if f=19 then (1/75:ℚ) else if f=31 then (1/30:ℚ) else (2/395:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨62,563,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (1/281:ℚ) else if f=37 then (1/36:ℚ) else if f=47 then (1/281:ℚ) else (1/243:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨62,482,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (2/481:ℚ) else if f=31 then (2/481:ℚ) else if f=37 then (1/36:ℚ) else (2/481:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨74,808,7,(fun f => if f=11 then (2/807:ℚ) else if f=41 then (1/81:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/807:ℚ)),(2/807:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,648,7,(fun f => if f=11 then (2/647:ℚ) else if f=37 then (2/647:ℚ) else if f=41 then (1/81:ℚ) else if f=47 then (2/647:ℚ) else (1/243:ℚ)),(2/647:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨62,526,7,(fun f => if f=11 then (2/525:ℚ) else if f=31 then (2/525:ℚ) else if f=37 then (1/36:ℚ) else if f=41 then (1/81:ℚ) else (2/525:ℚ)),(2/525:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 41 := by omega
    refine Or.inr ⟨128,1378,13,(fun f => if f=37 then (2/1377:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (2/1377:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/1377:ℚ)),(2/1377:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 40 := by omega
    refine Or.inr ⟨128,2193,13,(fun f => if f=41 then (1/81:ℚ) else if f=43 then (1/1096:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=73 then (1/1096:ℚ) else (1/1096:ℚ)),(1/1096:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 41 := by omega
    refine Or.inr ⟨128,1401,13,(fun f => if f=41 then (1/81:ℚ) else if f=43 then (1/700:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (1/700:ℚ)),(1/700:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨128,975,13,(fun f => if f=37 then (1/487:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (1/487:ℚ) else if f=47 then (1/375:ℚ) else (1/243:ℚ)),(1/487:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨74,921,7,(fun f => if f=31 then (1/460:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (1/460:ℚ) else if f=47 then (1/375:ℚ) else (1/460:ℚ)),(1/460:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,718,7,(fun f => if f=31 then (2/717:ℚ) else if f=37 then (2/717:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (2/717:ℚ) else (2/717:ℚ)),(2/717:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 41 := by omega
    refine Or.inr ⟨128,1147,13,(fun f => if f=41 then (1/81:ℚ) else if f=43 then (1/573:ℚ) else if f=61 then (1/243:ℚ) else if f=73 then (1/573:ℚ) else (1/573:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨128,837,13,(fun f => if f=41 then (1/81:ℚ) else if f=43 then (1/418:ℚ) else if f=61 then (1/243:ℚ) else (1/418:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,667,7,(fun f => if f=37 then (1/333:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (1/333:ℚ) else (1/243:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,642,7,(fun f => if f=31 then (2/641:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (2/641:ℚ) else (2/641:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨74,538,7,(fun f => if f=31 then (2/537:ℚ) else if f=37 then (2/537:ℚ) else if f=41 then (1/81:ℚ) else (2/537:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨62,499,7,(fun f => if f=11 then (1/249:ℚ) else if f=37 then (1/36:ℚ) else if f=41 then (1/81:ℚ) else (1/243:ℚ)),(184/16185:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨62,424,7,(fun f => if f=11 then (2/423:ℚ) else if f=31 then (2/423:ℚ) else if f=37 then (1/36:ℚ) else (1/81:ℚ)),(293/27495:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 41 := by omega
    refine Or.inr ⟨84,1008,7,(fun f => if f=43 then (2/1007:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=73 then (2/1007:ℚ) else (1/165:ℚ)),(2/1007:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨84,924,7,(fun f => if f=7 then (1/111:ℚ) else if f=43 then (2/923:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/923:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,744,7,(fun f => if f=7 then (1/111:ℚ) else if f=37 then (2/743:ℚ) else if f=43 then (2/743:ℚ) else if f=47 then (2/743:ℚ) else (1/243:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,717,7,(fun f => if f=7 then (1/111:ℚ) else if f=31 then (1/358:ℚ) else if f=43 then (1/358:ℚ) else if f=47 then (1/358:ℚ) else (1/358:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨74,606,7,(fun f => if f=7 then (1/111:ℚ) else if f=31 then (2/605:ℚ) else if f=37 then (2/605:ℚ) else if f=43 then (2/605:ℚ) else (2/605:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 42 := by omega
    refine Or.inr ⟨74,703,7,(fun f => if f=7 then (1/111:ℚ) else if f=43 then (1/351:ℚ) else if f=61 then (1/243:ℚ) else if f=71 then (1/141:ℚ) else (1/351:ℚ)),(1/351:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,580,7,(fun f => if f=7 then (1/111:ℚ) else if f=37 then (2/579:ℚ) else if f=43 then (2/579:ℚ) else if f=61 then (1/243:ℚ) else (1/141:ℚ)),(2/579:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 43 := by omega
    refine Or.inr ⟨74,673,7,(fun f => if f=7 then (54/3895:ℚ) else if f=43 then (1/336:ℚ) else if f=61 then (1/243:ℚ) else (1/336:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨74,575,7,(fun f => if f=7 then (54/3895:ℚ) else if f=37 then (1/287:ℚ) else if f=43 then (1/287:ℚ) else (1/243:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨62,490,7,(fun f => if f=7 then (29/2870:ℚ) else if f=31 then (2/489:ℚ) else if f=37 then (1/36:ℚ) else (2/489:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨62,462,7,(fun f => if f=7 then (29/2870:ℚ) else if f=11 then (2/461:ℚ) else if f=37 then (1/36:ℚ) else (2/461:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨62,407,7,(fun f => if f=7 then (29/2870:ℚ) else if f=11 then (1/203:ℚ) else if f=31 then (1/203:ℚ) else (1/36:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨48,342,7,(fun f => if f=7 then (29/2870:ℚ) else if f=11 then (2/341:ℚ) else if f=19 then (1/75:ℚ) else (1/30:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨42,233,7,(fun f => if f=11 then (1/21:ℚ) else if f=19 then (1/75:ℚ) else (1/81:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨44,278,7,(fun f => if f=7 then (1/111:ℚ) else if f=19 then (1/75:ℚ) else (2/277:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,324,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (2/323:ℚ) else if f=37 then (1/36:ℚ) else (2/323:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 44 := by omega
    refine Or.inr ⟨48,398,7,(fun f => if f=37 then (1/36:ℚ) else if f=41 then (1/81:ℚ) else if f=43 then (2/397:ℚ) else (2/397:ℚ)),(2/397:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨48,328,7,(fun f => if f=37 then (1/36:ℚ) else if f=41 then (1/81:ℚ) else (2/327:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨44,276,7,(fun f => if f=11 then (2/275:ℚ) else if f=37 then (1/36:ℚ) else (1/81:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 45 := by omega
    refine Or.inr ⟨48,383,7,(fun f => if f=7 then (1/111:ℚ) else if f=37 then (1/36:ℚ) else if f=43 then (1/191:ℚ) else (1/191:ℚ)),(70/4551:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨48,328,7,(fun f => if f=7 then (29/2870:ℚ) else if f=37 then (1/36:ℚ) else (2/327:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨48,284,7,(fun f => if f=7 then (29/2870:ℚ) else if f=11 then (2/283:ℚ) else (1/36:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 48 := by omega
    refine Or.inr ⟨44,247,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (1/123:ℚ) else (1/75:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨42,254,7,(fun f => if f=11 then (1/21:ℚ) else if f=29 then (2/253:ℚ) else if f=31 then (1/30:ℚ) else (1/81:ℚ)),(2/253:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 46 := by omega
    refine Or.inr ⟨44,303,7,(fun f => if f=7 then (1/111:ℚ) else if f=29 then (1/151:ℚ) else if f=31 then (1/30:ℚ) else (1/151:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 47 := by omega
    refine Or.inr ⟨44,266,7,(fun f => if f=7 then (1/111:ℚ) else if f=11 then (2/265:ℚ) else if f=29 then (2/265:ℚ) else (1/30:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel
  · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
    obtain rfl : l = 48 := by omega
    refine Or.inr ⟨32,190,7,(fun f => if f=7 then (2/189:ℚ) else if f=11 then (1/21:ℚ) else (2/189:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [v, Small]
      decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1.H1 := by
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
  change (∃ W : Family, W 49 13 2 32768 {5,11,13} ∧ valid W) →
    (∃ W : Family, W 49 17 0 32768 {5,7,11,17} ∧ valid W) →
    (∃ W : Family, W 50 11 2 16384 {5,7,11} ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩
  obtain ⟨C, h19, h29, h31, zc, sc⟩ :
      ∃ W : Family, W 49 19 2 65536 {7,11,19} ∧ W 49 29 1 32768 {7,11,29} ∧ W 49 31 2 524288 {5,7,11,31} ∧ valid W := closed_successors
  let initial : Family := fun l b c D X => (l=50 ∧ b=11 ∧ c=2 ∧ D=16384 ∧ X={5,7,11})
  let successors : Family := fun l b c D X =>
    (l=49 ∧ b=13 ∧ c=2 ∧ D=32768 ∧ X={5,11,13}) ∨
    (l=49 ∧ b=17 ∧ c=0 ∧ D=32768 ∧ X={5,7,11,17}) ∨
    (l=49 ∧ b=19 ∧ c=2 ∧ D=65536 ∧ X={7,11,19}) ∨
    (l=49 ∧ b=29 ∧ c=1 ∧ D=32768 ∧ X={7,11,29}) ∨
    (l=49 ∧ b=31 ∧ c=2 ∧ D=524288 ∧ X={5,7,11,31})
  let V : Family := fun l b c D X => initial l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X
  have inc (l b c D : ℕ) (X : Finset ℕ) (h : successors l b c D X) : V l b c D X := by
    rcases h with h | h | h | h | h <;> rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr h19))
    · exact Or.inr (Or.inr (Or.inr h29))
    · exact Or.inr (Or.inr (Or.inr h31))
  have liftStep (W : Family) (inc : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hy hn
      exact inc _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  refine ⟨V, Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
  · intro b c D X h
    rcases h with h | h | h | h
    · have he : (0 : ℕ) = 50 := h.1
      omega
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
    · exact zc _ _ _ _ h
  · intro l b c D X h
    rcases h with h | h | h | h
    · apply liftStep successors inc
      rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
      obtain rfl : l = 49 := by omega
      refine Or.inr ⟨32,199,7,(fun f => if f=5 then (1/39:ℚ) else if f=7 then (1/99:ℚ) else (1/21:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals
        try dsimp only [v, successors]
        decide +kernel
    · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) _ _ _ _ _ (sb _ _ _ _ _ h)
    · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr h))) _ _ _ _ _ (sc _ _ _ _ _ h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1
