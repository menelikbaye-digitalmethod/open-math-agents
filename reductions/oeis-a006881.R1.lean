import OMAStatements.S_oeis_a006881
import Mathlib.Tactic.IntervalCases

/-!
Certify the required primes below 83 and every integer from 83 through 1024.
An arbitrary multiple p(r+s) is covered as well when p, r, s are prime and
both r and s differ from p, by using the two squarefree products pr and ps.
The remaining cases are grouped by parity.
-/

namespace OMA.R_oeis_a006881_R1

open OMA.S_oeis_a006881

private theorem witness {n a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a≠b)
    (hc : c.Prime) (hd : d.Prime) (hcd : c≠d)
    (he : n = a*b+c*d) : IsSumOfTwo n :=
  ⟨a*b, c*d, ⟨a,b,ha,hb,hab,rfl⟩, ⟨c,d,hc,hd,hcd,rfl⟩, he⟩

private theorem certify (lo : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ i : Fin xs.length,
      let (a,b,c,d) := xs.getD i.val (0,0,0,0)
      a.Prime ∧ b.Prime ∧ a≠b ∧ c.Prime ∧ d.Prime ∧ c≠d ∧ lo+i.val=a*b+c*d)
    (n : ℕ) (hl : lo ≤ n) (hu : n < lo+xs.length) : IsSumOfTwo n := by
  let i : Fin xs.length := ⟨n-lo, by omega⟩
  have he := h i
  have hk : lo+i.val=n := by dsimp [i]; omega
  cases hrow : xs.getD i.val (0,0,0,0) with
  | mk a rest =>
    rcases rest with ⟨b,c,d⟩
    rw [hrow,hk] at he
    obtain ⟨ha,hb,hab,hc,hd,hcd,he⟩ := he
    exact witness ha hb hab hc hd hcd he

set_option maxRecDepth 4000 in
private theorem block83 (n : ℕ) (hl : 83 ≤ n) (hu : n < 121) : IsSumOfTwo n :=
  certify 83 [(2,3,7,11), (2,5,2,37), (2,17,3,17), (3,7,5,13), (2,5,7,11), (2,3,2,41), (3,5,2,37), (3,7,3,23), (2,3,5,17), (2,3,2,43), (2,3,3,29), (3,13,5,11), (2,5,5,17), (2,5,2,43), (2,3,7,13), (3,7,7,11), (2,3,3,31), (2,3,2,47), (2,3,5,19), (3,5,3,29), (2,5,3,31), (2,5,2,47), (2,5,5,19), (3,5,7,13), (2,7,3,31), (2,7,2,47), (2,7,5,19), (3,5,5,19), (2,13,5,17), (2,3,2,53), (2,11,7,13), (3,7,3,31), (3,7,2,47), (2,5,2,53), (2,3,3,37), (3,11,5,17), (2,13,3,31), (2,7,2,53)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block121 (n : ℕ) (hl : 121 ≤ n) (hu : n < 159) : IsSumOfTwo n :=
  certify 121 [(2,3,5,23), (5,7,3,29), (2,19,5,17), (2,3,2,59), (2,3,7,17), (3,5,3,37), (3,7,2,53), (2,3,2,61), (2,3,3,41), (3,5,5,23), (2,19,3,31), (2,5,2,61), (2,5,3,41), (3,5,7,17), (2,3,3,43), (2,7,2,61), (2,7,3,41), (3,5,3,41), (2,3,7,19), (2,3,2,67), (2,11,7,17), (3,17,7,13), (2,5,7,19), (2,5,2,67), (2,11,3,41), (5,7,3,37), (2,3,3,47), (2,3,2,71), (2,3,11,13), (3,7,3,43), (2,3,5,29), (2,3,2,73), (2,5,11,13), (3,7,7,19), (2,5,5,29), (2,5,2,73), (2,7,11,13), (3,5,11,13)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block159 (n : ℕ) (hl : 159 ≤ n) (hu : n < 197) : IsSumOfTwo n :=
  certify 159 [(2,7,5,29), (2,7,2,73), (2,3,5,31), (3,7,3,47), (3,7,2,71), (2,3,2,79), (2,3,3,53), (3,7,5,29), (2,3,7,23), (2,5,2,79), (2,5,3,53), (3,5,5,31), (2,5,7,23), (2,3,2,83), (2,7,3,53), (3,5,3,53), (2,7,7,23), (2,5,2,83), (2,11,5,31), (3,11,5,29), (3,7,2,79), (2,7,2,83), (3,5,2,83), (3,7,7,23), (2,3,3,59), (2,3,2,89), (2,13,3,53), (3,19,3,43), (2,5,3,59), (2,5,2,89), (2,3,3,61), (5,7,5,31), (2,3,5,37), (2,7,2,89), (2,3,11,17), (3,11,7,23), (2,5,5,37), (5,7,7,23)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n < 235) : IsSumOfTwo n :=
  certify 197 [(2,5,11,17), (3,5,3,61), (2,7,5,37), (2,3,2,97), (2,7,11,17), (3,5,11,17), (2,13,3,59), (2,5,2,97), (2,11,3,61), (3,7,5,37), (2,3,3,67), (2,3,2,101), (2,3,7,29), (3,11,3,59), (2,3,5,41), (2,3,2,103), (2,5,7,29), (5,11,3,53), (2,3,11,19), (2,5,2,103), (2,7,7,29), (3,5,7,29), (2,3,3,71), (2,3,2,107), (2,3,5,43), (3,7,3,67), (2,3,7,31), (2,3,2,109), (2,3,3,73), (3,7,5,41), (2,3,13,17), (2,5,2,109), (2,5,3,73), (3,5,5,43), (2,5,13,17), (2,3,2,113), (2,7,3,73), (3,5,3,73)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block235 (n : ℕ) (hl : 235 ≤ n) (hu : n < 273) : IsSumOfTwo n :=
  certify 235 [(2,7,13,17), (2,5,2,113), (2,11,5,43), (3,7,7,31), (3,7,2,109), (2,7,2,113), (2,3,5,47), (3,7,13,17), (2,3,3,79), (2,13,2,109), (2,5,5,47), (3,11,3,71), (2,5,3,79), (2,11,2,113), (2,7,5,47), (3,5,5,47), (2,7,3,79), (3,5,3,79), (2,3,13,19), (3,11,13,17), (2,3,3,83), (3,7,5,47), (2,5,13,19), (3,7,3,79), (2,3,11,23), (2,3,2,127), (2,7,13,19), (3,5,13,19), (2,5,11,23), (2,5,2,127), (2,3,7,37), (3,17,5,43), (2,7,11,23), (2,3,2,131), (2,5,7,37), (3,7,3,83), (2,3,5,53), (2,5,2,131)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block273 (n : ℕ) (hl : 273 ≤ n) (hu : n < 311) : IsSumOfTwo n :=
  certify 273 [(2,3,3,89), (3,5,7,37), (2,5,5,53), (2,7,2,131), (2,5,3,89), (3,19,13,17), (2,7,5,53), (2,3,2,137), (2,7,3,89), (3,5,3,89), (3,7,2,131), (2,3,2,139), (2,13,7,37), (3,7,5,53), (2,11,5,53), (2,5,2,139), (3,5,2,137), (5,11,5,47), (2,13,5,53), (2,7,2,139), (2,3,7,41), (5,7,7,37), (3,7,2,137), (2,11,2,137), (2,3,3,97), (3,11,5,53), (3,7,2,139), (2,11,2,139), (2,3,5,59), (3,5,7,41), (2,19,5,53), (2,3,2,149), (2,3,13,23), (3,5,3,97), (2,3,7,43), (2,3,2,151), (2,3,3,101), (3,5,5,59)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block311 (n : ℕ) (hl : 311 ≤ n) (hu : n < 349) : IsSumOfTwo n :=
  certify 311 [(2,3,5,61), (2,5,2,151), (2,5,3,101), (3,5,13,23), (2,3,3,103), (2,7,2,151), (2,7,3,101), (3,5,3,101), (2,5,3,103), (2,3,2,157), (2,11,13,23), (3,7,7,43), (2,7,3,103), (2,5,2,157), (2,3,11,29), (3,7,5,61), (2,3,3,107), (2,7,2,157), (2,3,17,19), (3,7,3,103), (2,5,3,107), (2,3,2,163), (2,3,3,109), (3,5,11,29), (2,3,7,47), (2,5,2,163), (2,5,3,109), (3,5,17,19), (2,5,7,47), (2,3,2,167), (2,3,5,67), (3,5,3,109), (2,7,7,47), (2,5,2,167), (2,3,3,113), (3,17,5,59), (2,3,11,31), (2,7,2,167)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block349 (n : ℕ) (hl : 349 ≤ n) (hu : n < 387) : IsSumOfTwo n :=
  certify 349 [(2,5,3,113), (3,5,5,67), (2,5,11,31), (2,3,2,173), (2,7,3,113), (3,5,3,113), (2,7,11,31), (2,5,2,173), (2,11,5,67), (5,7,17,19), (3,11,2,163), (2,7,2,173), (2,3,5,71), (3,7,11,31), (2,11,11,31), (2,3,2,179), (2,5,5,71), (3,13,3,109), (3,7,2,173), (2,3,2,181), (2,7,5,71), (3,5,5,71), (2,3,5,73), (2,5,2,181), (3,5,2,179), (3,11,11,31), (2,5,5,73), (2,7,2,181), (2,3,7,53), (3,13,3,113), (2,7,5,73), (3,5,5,73), (2,5,7,53), (5,11,3,109), (2,3,13,29), (2,11,2,181), (2,7,7,53), (3,5,7,53)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block387 (n : ℕ) (hl : 387 ≤ n) (hu : n < 425) : IsSumOfTwo n :=
  certify 387 [(2,3,3,127), (2,3,2,191), (2,17,5,71), (5,7,5,71), (2,5,3,127), (2,3,2,193), (2,11,7,53), (3,13,5,71), (2,7,3,127), (2,5,2,193), (2,3,17,23), (3,7,13,29), (2,3,3,131), (2,3,2,197), (2,3,5,79), (3,7,3,127), (2,5,3,131), (2,3,2,199), (2,5,5,79), (3,5,17,23), (2,7,3,131), (2,5,2,199), (2,3,13,31), (3,5,5,79), (2,17,13,29), (2,7,2,199), (2,3,11,37), (3,7,3,131), (3,7,2,197), (3,7,5,79), (2,3,3,137), (3,5,13,31), (2,3,7,59), (2,11,2,199), (2,3,5,83), (3,5,11,37), (2,3,3,139), (3,7,13,31)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block425 (n : ℕ) (hl : 425 ≤ n) (hu : n < 463) : IsSumOfTwo n :=
  certify 425 [(2,5,5,83), (3,5,3,137), (2,5,3,139), (2,3,2,211), (2,7,5,83), (3,5,5,83), (2,7,3,139), (2,5,2,211), (2,3,7,61), (3,7,7,59), (2,11,7,59), (2,7,2,211), (2,5,7,61), (3,7,3,139), (2,11,3,139), (3,11,11,37), (2,7,7,61), (3,5,7,61), (2,3,19,23), (2,11,2,211), (2,17,3,137), (3,11,7,59), (2,5,19,23), (3,7,7,61), (2,11,7,61), (3,11,3,139), (2,3,5,89), (2,3,2,223), (2,3,3,149), (3,13,5,83), (2,5,5,89), (2,5,2,223), (2,3,11,41), (3,7,19,23), (2,3,3,151), (2,3,2,227), (2,5,11,41), (3,5,3,149)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block463 (n : ℕ) (hl : 463 ≤ n) (hu : n < 501) : IsSumOfTwo n :=
  certify 463 [(2,5,3,151), (2,3,2,229), (2,7,11,41), (3,5,11,41), (2,7,3,151), (2,5,2,229), (3,5,2,227), (3,11,19,23), (2,13,5,89), (2,3,2,233), (3,5,2,229), (3,7,3,151), (2,3,7,67), (2,5,2,233), (2,3,3,157), (3,11,5,89), (2,3,11,43), (2,7,2,233), (2,5,3,157), (5,7,3,149), (2,5,11,43), (2,3,2,239), (2,7,3,157), (3,5,3,157), (2,3,13,37), (2,3,2,241), (5,7,2,227), (3,7,7,67), (2,3,5,97), (2,5,2,241), (3,5,2,239), (3,7,11,43), (2,3,3,163), (2,7,2,241), (3,5,2,241), (3,17,3,149), (2,3,17,29), (3,5,5,97)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block501 (n : ℕ) (hl : 501 ≤ n) (hu : n < 539) : IsSumOfTwo n :=
  certify 501 [(5,7,2,233), (3,7,13,37), (2,3,7,71), (3,5,3,163), (2,17,3,157), (3,7,5,97), (2,3,3,167), (2,3,2,251), (2,19,3,157), (3,7,3,163), (2,3,5,101), (2,5,2,251), (5,7,2,239), (3,7,17,29), (2,5,5,101), (2,7,2,251), (2,3,7,73), (3,7,7,71), (2,7,5,101), (2,3,2,257), (2,3,5,103), (3,7,3,167), (2,3,11,47), (2,5,2,257), (2,3,3,173), (3,5,7,73), (2,5,11,47), (2,7,2,257), (2,5,3,173), (3,5,5,103), (2,7,11,47), (2,3,2,263), (2,3,17,31), (3,5,3,173), (3,7,2,257), (2,5,2,263), (2,5,17,31), (3,7,11,47)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block539 (n : ℕ) (hl : 539 ≤ n) (hu : n < 577) : IsSumOfTwo n :=
  certify 539 [(2,3,13,41), (2,7,2,263), (2,3,5,107), (3,5,17,31), (2,3,3,179), (2,3,2,269), (2,5,5,107), (5,7,7,73), (2,5,3,179), (2,3,2,271), (2,3,3,181), (3,5,5,107), (2,3,5,109), (2,5,2,271), (2,5,3,181), (3,7,13,41), (2,5,5,109), (2,7,2,271), (2,3,19,29), (3,5,3,181), (2,3,7,79), (2,3,2,277), (2,5,19,29), (5,7,17,31), (2,5,7,79), (2,5,2,277), (2,3,13,43), (3,5,19,29), (2,7,7,79), (2,3,2,281), (2,5,13,43), (3,11,3,179), (2,3,5,113), (2,3,2,283), (2,7,13,43), (3,5,13,43), (2,5,5,113), (2,5,2,283)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block577 (n : ℕ) (hl : 577 ≤ n) (hu : n < 615) : IsSumOfTwo n :=
  certify 577 [(3,5,2,281), (3,11,5,109), (2,3,3,191), (2,7,2,283), (3,5,2,283), (3,13,3,181), (2,5,3,191), (2,11,2,281), (2,3,3,193), (3,7,5,113), (2,3,7,83), (3,5,3,191), (2,3,11,53), (3,13,19,29), (2,5,7,83), (2,3,2,293), (2,5,11,53), (3,5,3,193), (2,3,19,31), (2,5,2,293), (2,3,3,197), (3,5,11,53), (2,5,19,31), (2,7,2,293), (2,5,3,197), (3,7,7,83), (2,3,3,199), (3,5,19,31), (2,7,3,197), (3,5,3,197), (2,5,3,199), (2,11,2,293), (2,13,11,53), (3,7,19,31), (2,7,3,199), (3,5,3,199), (2,11,3,197), (3,11,7,83)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block615 (n : ℕ) (hl : 615 ≤ n) (hu : n < 653) : IsSumOfTwo n :=
  certify 615 [(2,13,19,31), (3,11,11,53), (2,3,13,47), (3,7,3,199), (2,11,3,199), (2,3,2,307), (2,5,13,47), (3,11,19,31), (2,13,3,199), (2,5,2,307), (2,7,13,47), (3,5,13,47), (2,19,19,31), (2,3,2,311), (2,3,7,89), (3,11,3,199), (2,17,3,199), (2,3,2,313), (2,5,7,89), (3,17,11,53), (2,3,17,37), (2,5,2,313), (2,7,7,89), (3,5,7,89), (2,3,3,211), (2,3,2,317), (2,3,5,127), (3,17,3,197), (2,5,3,211), (2,5,2,317), (2,5,5,127), (5,7,13,47), (2,7,3,211), (2,7,2,317), (2,7,5,127), (3,5,5,127), (2,11,17,37), (2,13,2,313)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block653 (n : ℕ) (hl : 653 ≤ n) (hu : n < 691) : IsSumOfTwo n :=
  certify 653 [(3,13,2,307), (3,7,3,211), (2,3,11,59), (3,7,5,127), (2,11,5,127), (5,7,7,89), (2,5,11,59), (2,13,2,317), (2,3,5,131), (3,11,17,37), (2,7,11,59), (3,5,11,59), (2,5,5,131), (3,11,3,211), (3,11,2,317), (2,3,2,331), (2,7,5,131), (3,5,5,131), (2,11,11,59), (2,5,2,331), (2,3,23,29), (3,13,5,127), (2,3,3,223), (2,7,2,331), (2,3,11,61), (5,11,7,89), (2,5,3,223), (2,3,2,337), (2,5,11,61), (3,5,23,29), (2,7,3,223), (2,5,2,337), (2,3,7,97), (3,5,11,61), (2,3,3,227), (2,7,2,337), (2,5,7,97), (3,7,3,223)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block691 (n : ℕ) (hl : 691 ≤ n) (hu : n < 729) : IsSumOfTwo n :=
  certify 691 [(2,3,5,137), (3,7,11,61), (2,3,3,229), (3,5,7,97), (2,3,13,53), (3,5,3,227), (2,5,3,229), (5,13,3,211), (2,5,13,53), (2,3,2,347), (2,3,5,139), (3,5,3,229), (2,3,17,41), (2,3,2,349), (2,3,3,233), (3,7,5,137), (2,5,17,41), (2,5,2,349), (2,3,19,37), (3,5,5,139), (2,7,17,41), (2,3,2,353), (2,3,7,101), (3,5,3,233), (3,7,2,347), (2,5,2,353), (2,5,7,101), (3,5,19,37), (2,3,23,31), (2,7,2,353), (2,7,7,101), (3,5,7,101), (2,3,3,239), (2,3,2,359), (2,11,19,37), (3,13,3,229), (2,3,7,103), (2,5,2,359)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block729 (n : ℕ) (hl : 729 ≤ n) (hu : n < 767) : IsSumOfTwo n :=
  certify 729 [(2,3,3,241), (3,11,17,41), (2,5,7,103), (2,7,2,359), (2,5,3,241), (3,7,23,31), (2,7,7,103), (3,5,7,103), (2,3,17,43), (3,5,3,241), (3,7,2,359), (2,3,2,367), (2,5,17,43), (3,7,7,103), (2,3,11,67), (2,5,2,367), (2,7,17,43), (3,5,17,43), (2,5,11,67), (2,7,2,367), (3,5,2,367), (3,11,3,239), (2,3,5,149), (2,3,2,373), (2,11,17,43), (3,11,7,103), (2,3,7,107), (2,5,2,373), (2,13,17,43), (3,7,11,67), (2,3,3,251), (2,7,2,373), (2,3,5,151), (3,13,3,241), (2,5,3,251), (2,3,2,379), (2,5,5,151), (3,7,5,149)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block767 (n : ℕ) (hl : 767 ≤ n) (hu : n < 805) : IsSumOfTwo n :=
  certify 767 [(2,7,3,251), (2,5,2,379), (2,3,7,109), (3,5,5,151), (2,11,7,107), (2,3,2,383), (2,3,13,59), (3,7,3,251), (2,11,3,251), (2,5,2,383), (2,3,3,257), (3,5,7,109), (3,7,2,379), (2,7,2,383), (2,5,3,257), (3,5,13,59), (2,17,7,107), (2,3,2,389), (2,3,19,41), (3,5,3,257), (2,3,11,71), (2,5,2,389), (2,5,19,41), (5,7,5,151), (2,3,5,157), (2,7,2,389), (2,7,19,41), (3,5,19,41), (2,3,3,263), (3,5,11,71), (2,3,7,113), (5,7,7,109), (2,3,13,61), (2,3,2,397), (2,5,7,113), (3,7,11,71), (2,5,13,61), (2,5,2,397)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block805 (n : ℕ) (hl : 805 ≤ n) (hu : n < 843) : IsSumOfTwo n :=
  certify 805 [(2,3,17,47), (3,5,7,113), (2,7,13,61), (2,3,2,401), (2,3,11,73), (3,7,3,263), (2,11,3,263), (2,5,2,401), (2,3,3,269), (3,5,17,47), (3,7,2,397), (2,7,2,401), (2,5,3,269), (3,5,11,73), (2,3,3,271), (3,7,17,47), (2,3,5,163), (3,5,3,269), (2,3,19,43), (2,3,2,409), (2,5,5,163), (3,11,13,61), (2,5,19,43), (2,5,2,409), (2,7,5,163), (3,5,5,163), (2,7,19,43), (2,7,2,409), (3,5,2,409), (3,7,3,271), (2,11,3,271), (3,7,5,163), (2,3,3,277), (3,7,19,43), (3,7,2,409), (2,11,2,409), (2,3,5,167), (5,7,3,269)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block843 (n : ℕ) (hl : 843 ≤ n) (hu : n < 881) : IsSumOfTwo n :=
  certify 843 [(2,13,19,43), (2,3,2,419), (2,5,5,167), (3,5,3,277), (2,17,3,271), (2,3,2,421), (2,3,3,281), (3,5,5,167), (3,11,2,409), (2,5,2,421), (2,5,3,281), (3,13,5,163), (2,3,3,283), (2,7,2,421), (2,3,23,37), (3,5,3,281), (2,5,3,283), (2,11,2,419), (2,5,23,37), (5,11,3,269), (2,7,3,283), (3,5,3,283), (2,7,23,37), (3,5,23,37), (5,13,2,401), (2,3,2,431), (2,13,3,281), (3,7,3,283), (2,3,5,173), (2,3,2,433), (2,11,23,37), (3,13,5,167), (2,3,11,79), (2,5,2,433), (2,3,13,67), (5,7,3,281), (2,5,11,79), (2,7,2,433)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block881 (n : ℕ) (hl : 881 ≤ n) (hu : n < 919) : IsSumOfTwo n :=
  certify 881 [(2,5,13,67), (3,11,3,283), (2,7,11,79), (2,3,2,439), (2,3,3,293), (3,5,13,67), (3,7,2,433), (2,5,2,439), (2,5,3,293), (3,7,11,79), (2,11,11,79), (2,3,2,443), (2,7,3,293), (3,5,3,293), (2,3,7,127), (2,5,2,443), (2,13,13,67), (3,11,5,173), (2,3,19,47), (2,7,2,443), (2,3,5,179), (3,11,11,79), (2,5,19,47), (2,3,2,449), (2,3,29,31), (5,7,13,67), (2,3,17,53), (2,5,2,449), (2,5,29,31), (3,5,5,179), (2,3,5,181), (2,7,2,449), (2,7,29,31), (3,5,29,31), (2,5,5,181), (3,5,17,53), (2,11,5,179), (3,13,3,293)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block919 (n : ℕ) (hl : 919 ≤ n) (hu : n < 957) : IsSumOfTwo n :=
  certify 919 [(2,3,11,83), (2,3,2,457), (2,11,29,31), (3,7,17,53), (2,3,7,131), (2,5,2,457), (2,13,29,31), (3,7,5,181), (2,3,3,307), (2,3,2,461), (2,3,13,71), (5,7,5,179), (2,5,3,307), (2,3,2,463), (2,5,13,71), (3,7,11,83), (2,7,3,307), (2,5,2,463), (2,7,13,71), (3,5,13,71), (2,3,3,311), (2,3,2,467), (3,5,2,463), (3,7,3,307), (2,5,3,311), (2,5,2,467), (2,3,3,313), (3,11,11,83), (2,7,3,311), (2,7,2,467), (2,3,23,41), (3,11,7,131), (2,17,7,131), (2,13,2,463), (2,5,23,41), (3,5,3,313), (2,3,13,73), (2,11,2,467)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block957 (n : ℕ) (hl : 957 ≤ n) (hu : n < 995) : IsSumOfTwo n :=
  certify 957 [(2,3,3,317), (3,5,23,41), (2,5,13,73), (3,7,3,313), (2,3,5,191), (3,13,13,71), (2,7,13,73), (2,3,2,479), (2,3,7,137), (3,5,3,317), (3,11,2,467), (2,5,2,479), (2,5,7,137), (3,5,5,191), (2,3,5,193), (2,7,2,479), (2,7,7,137), (3,5,7,137), (2,5,5,193), (3,7,5,191), (2,11,5,191), (5,7,23,41), (2,3,7,139), (2,3,2,487), (2,11,7,137), (3,11,13,73), (2,5,7,139), (2,5,2,487), (2,3,11,89), (3,7,5,193), (2,7,7,139), (2,3,2,491), (2,5,11,89), (5,7,5,191), (2,3,5,197), (2,5,2,491), (2,7,11,89), (3,5,11,89)] (by decide +kernel) n hl hu

set_option maxRecDepth 4000 in
private theorem block995 (n : ℕ) (hl : 995 ≤ n) (hu : n < 1025) : IsSumOfTwo n :=
  certify 995 [(2,3,23,43), (2,7,2,491), (3,5,2,491), (3,11,5,193), (2,3,3,331), (3,5,5,197), (2,3,5,199), (3,17,3,317), (2,5,3,331), (2,3,2,499), (2,5,5,199), (3,7,5,197), (2,7,3,331), (2,5,2,499), (2,3,17,59), (3,5,5,199), (2,11,23,43), (2,3,2,503), (2,3,19,53), (3,7,3,331), (2,11,3,331), (2,5,2,503), (2,3,3,337), (3,5,17,59), (3,7,2,499), (2,7,2,503), (2,5,3,337), (3,5,19,53), (2,17,23,43), (2,3,2,509)] (by decide +kernel) n hl hu

private theorem small (n : ℕ) (hl : 83 ≤ n) (hu : n ≤ 1024) : IsSumOfTwo n := by
  by_cases h121 : n < 121
  · exact block83 n (by omega) h121
  by_cases h159 : n < 159
  · exact block121 n (by omega) h159
  by_cases h197 : n < 197
  · exact block159 n (by omega) h197
  by_cases h235 : n < 235
  · exact block197 n (by omega) h235
  by_cases h273 : n < 273
  · exact block235 n (by omega) h273
  by_cases h311 : n < 311
  · exact block273 n (by omega) h311
  by_cases h349 : n < 349
  · exact block311 n (by omega) h349
  by_cases h387 : n < 387
  · exact block349 n (by omega) h387
  by_cases h425 : n < 425
  · exact block387 n (by omega) h425
  by_cases h463 : n < 463
  · exact block425 n (by omega) h463
  by_cases h501 : n < 501
  · exact block463 n (by omega) h501
  by_cases h539 : n < 539
  · exact block501 n (by omega) h539
  by_cases h577 : n < 577
  · exact block539 n (by omega) h577
  by_cases h615 : n < 615
  · exact block577 n (by omega) h615
  by_cases h653 : n < 653
  · exact block615 n (by omega) h653
  by_cases h691 : n < 691
  · exact block653 n (by omega) h691
  by_cases h729 : n < 729
  · exact block691 n (by omega) h729
  by_cases h767 : n < 767
  · exact block729 n (by omega) h767
  by_cases h805 : n < 805
  · exact block767 n (by omega) h805
  by_cases h843 : n < 843
  · exact block805 n (by omega) h843
  by_cases h881 : n < 881
  · exact block843 n (by omega) h881
  by_cases h919 : n < 919
  · exact block881 n (by omega) h919
  by_cases h957 : n < 957
  · exact block919 n (by omega) h957
  by_cases h995 : n < 995
  · exact block957 n (by omega) h995
  exact block995 n (by omega) (by omega)

private theorem smallPrimes (n : ℕ) (hl : 29 ≤ n) (hu : n < 83) (hp : n.Prime) :
    IsSumOfTwo n := by
  interval_cases n
  · exact witness (a:=2) (b:=7) (c:=3) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 30) hp).elim
  · exact witness (a:=2) (b:=5) (c:=3) (d:=7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 32) hp).elim
  · exact ((by decide : ¬ Nat.Prime 33) hp).elim
  · exact ((by decide : ¬ Nat.Prime 34) hp).elim
  · exact ((by decide : ¬ Nat.Prime 35) hp).elim
  · exact ((by decide : ¬ Nat.Prime 36) hp).elim
  · exact witness (a:=3) (b:=5) (c:=2) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 38) hp).elim
  · exact ((by decide : ¬ Nat.Prime 39) hp).elim
  · exact ((by decide : ¬ Nat.Prime 40) hp).elim
  · exact witness (a:=2) (b:=3) (c:=5) (d:=7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 42) hp).elim
  · exact witness (a:=2) (b:=5) (c:=3) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 44) hp).elim
  · exact ((by decide : ¬ Nat.Prime 45) hp).elim
  · exact ((by decide : ¬ Nat.Prime 46) hp).elim
  · exact witness (a:=2) (b:=7) (c:=3) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 48) hp).elim
  · exact ((by decide : ¬ Nat.Prime 49) hp).elim
  · exact ((by decide : ¬ Nat.Prime 50) hp).elim
  · exact ((by decide : ¬ Nat.Prime 51) hp).elim
  · exact ((by decide : ¬ Nat.Prime 52) hp).elim
  · exact witness (a:=2) (b:=7) (c:=3) (d:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 54) hp).elim
  · exact ((by decide : ¬ Nat.Prime 55) hp).elim
  · exact ((by decide : ¬ Nat.Prime 56) hp).elim
  · exact ((by decide : ¬ Nat.Prime 57) hp).elim
  · exact ((by decide : ¬ Nat.Prime 58) hp).elim
  · exact witness (a:=3) (b:=7) (c:=2) (d:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 60) hp).elim
  · exact witness (a:=2) (b:=3) (c:=5) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 62) hp).elim
  · exact ((by decide : ¬ Nat.Prime 63) hp).elim
  · exact ((by decide : ¬ Nat.Prime 64) hp).elim
  · exact ((by decide : ¬ Nat.Prime 65) hp).elim
  · exact ((by decide : ¬ Nat.Prime 66) hp).elim
  · exact witness (a:=2) (b:=5) (c:=3) (d:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 68) hp).elim
  · exact ((by decide : ¬ Nat.Prime 69) hp).elim
  · exact ((by decide : ¬ Nat.Prime 70) hp).elim
  · exact witness (a:=2) (b:=3) (c:=5) (d:=13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 72) hp).elim
  · exact witness (a:=3) (b:=5) (c:=2) (d:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 74) hp).elim
  · exact ((by decide : ¬ Nat.Prime 75) hp).elim
  · exact ((by decide : ¬ Nat.Prime 76) hp).elim
  · exact ((by decide : ¬ Nat.Prime 77) hp).elim
  · exact ((by decide : ¬ Nat.Prime 78) hp).elim
  · exact witness (a:=2) (b:=5) (c:=3) (d:=23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ((by decide : ¬ Nat.Prime 80) hp).elim
  · exact ((by decide : ¬ Nat.Prime 81) hp).elim
  · exact ((by decide : ¬ Nat.Prime 82) hp).elim

def H1 : Prop :=
  ∀ n : ℕ, 1024 < n → Even n →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠r ∧ p≠s ∧ n=p*(r+s)) →
    IsSumOfTwo n

def H2 : Prop :=
  ∀ n : ℕ, 1024 < n → Odd n →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠r ∧ p≠s ∧ n=p*(r+s)) →
    IsSumOfTwo n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006881.main := by
  intro h1 h2
  have big : ∀ n : ℕ, 83 ≤ n → IsSumOfTwo n := by
    intro n hn
    by_cases hsmall : n ≤ 1024
    · exact small n hn hsmall
    by_cases hfac : ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p≠r ∧ p≠s ∧ n=p*(r+s)
    · obtain ⟨p,r,s,hp,hr,hs,hpr,hps,he⟩ := hfac
      exact witness hp hr hpr hp hs hps (he.trans (Nat.mul_add p r s))
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he hfac
    · exact h2 n (by omega) ho hfac
  refine ⟨?_,big⟩
  intro p hp hlo
  by_cases hi : 83 ≤ p
  · exact big p hi
  · exact smallPrimes p hlo (by omega) hp

end OMA.R_oeis_a006881_R1
