import OMAStatements.S_oeis_a022566

namespace OMA.R_oeis_a022566_R1
open OMA.S_oeis_a022566
open scoped Pointwise

/-- A two-pair test using exactly the roots whose cubes can fall below the cutoff. -/
private lemma sieve {n limit cap : ℕ} (small : n ≤ limit) (cutoff : limit < cap^3) :
    let cubes := (Finset.range cap).image fun k : ℕ => k^3
    let pairs := cubes + cubes
    IsSum4Cubes n ↔ ∃ s ∈ pairs, s ≤ n ∧ n-s ∈ pairs := by
  let cubes := (Finset.range cap).image fun k : ℕ => k^3
  let pairs := cubes + cubes
  change IsSum4Cubes n ↔ ∃ s ∈ pairs, s ≤ n ∧ n-s ∈ pairs
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    have mem (k : ℕ) (hk : k^3 ≤ limit) : k^3 ∈ cubes := by
      have lt : k < cap := by
        by_contra! ge
        have big : cap^3 ≤ k^3 := by gcongr
        omega
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr lt,rfl⟩
    refine ⟨a^3+b^3,Finset.add_mem_add (mem a (by omega)) (mem b (by omega)),by omega,?_⟩
    have eq : a^3+b^3+c^3+d^3-(a^3+b^3) = c^3+d^3 := by omega
    rw [eq]
    exact Finset.add_mem_add (mem c (by omega)) (mem d (by omega))
  · rintro ⟨s,hs,le,ht⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨z,hz,w,hw,hzw⟩ := Finset.mem_add.mp ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨a,b,c,d,by omega⟩

private lemma residues (a : ℕ) :
    (a%3=0 ∧ a^3%9=0) ∨ (a%3=1 ∧ a^3%9=1) ∨ (a%3=2 ∧ a^3%9=8) := by
  obtain ⟨k,h|h|h⟩ : ∃ k : ℕ, a=3*k ∨ a=3*k+1 ∨ a=3*k+2 := ⟨a/3,by omega⟩
  · subst a
    have eq : (3*k)^3=9*(3*k^3) := by ring
    omega
  · subst a
    have eq : (3*k+1)^3=9*(3*k^3+3*k^2+k)+1 := by ring
    omega
  · subst a
    have eq : (3*k+2)^3=9*(3*k^3+6*k^2+4*k)+8 := by ring
    omega

/-- In the two extreme classes the four cube residues are forced.
The quotient polynomial comes from removing the common offset. -/
private lemma normalize (k r : ℕ) (hr : r=1 ∨ r=2) :
    let f := fun x : ℕ => 3*x^3+3*r*x^2+r^2*x
    IsSum4Cubes (9*k+4*r^3) ↔ ∃ a b c d : ℕ, k=f a+f b+f c+f d := by
  let f := fun x : ℕ => 3*x^3+3*r*x^2+r^2*x
  change IsSum4Cubes (9*k+4*r^3) ↔ ∃ a b c d : ℕ, k=f a+f b+f c+f d
  have expand (x : ℕ) : (3*x+r)^3=9*f x+r^3 := by dsimp [f]; ring
  constructor
  · rintro ⟨a,b,c,d,sum⟩
    have allEq : a%3=r ∧ b%3=r ∧ c%3=r ∧ d%3=r := by
      have ha := residues a
      have hb := residues b
      have hc := residues c
      have hd := residues d
      rcases hr with rfl|rfl <;> norm_num at sum <;> omega
    obtain ⟨ha,hb,hc,hd⟩ := allEq
    refine ⟨a/3,b/3,c/3,d/3,?_⟩
    have id (x : ℕ) (h : x%3=r) : x^3 = 9*f (x/3)+r^3 := by
      have eq : 3*(x/3)+r=x := by omega
      simpa only [eq] using expand (x/3)
    rw [id a ha,id b hb,id c hc,id d hd] at sum
    omega
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨3*a+r,3*b+r,3*c+r,3*d+r,by rw [expand,expand,expand,expand,h]; ring⟩

/-- Finite four-cube exceptions via complementary pairs of pair sums. -/
def H1 : Prop :=
  let cubes := (Finset.range 19464).image fun k : ℕ => k^3
  let pairs := cubes + cubes
  let missing := (Finset.range 7373170279851).filter fun n =>
      ¬ ∃ s ∈ pairs, s ≤ n ∧ n-s ∈ pairs
  missing.card=113936676 ∧ 7373170279850 ∈ missing

/-- Shifted polynomial sums for the residue classes 4 and 5 modulo 9. -/
def H2 : Prop := ∀ r : ℕ, r=1 ∨ r=2 → ∀ k : ℕ, 7373170279850 < 9*k+4*r^3 →
    let f := fun x : ℕ => 3*x^3+3*r*x^2+r^2*x
    ∃ a b c d : ℕ, k=f a+f b+f c+f d

/-- The other seven residue classes in the infinite tail. -/
def H3 : Prop := ∀ n : ℕ, 7373170279850 < n → n%9 ≠ 4 → n%9 ≠ 5 → IsSum4Cubes n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a022566.main := by
  intro finiteCheck extreme ordinary
  have tail (n : ℕ) (hn : 7373170279850 < n) : IsSum4Cubes n := by
    have lift (r k : ℕ) (hr : r=1 ∨ r=2) (eq : n=9*k+4*r^3) : IsSum4Cubes n := by
      subst n
      exact (normalize k r hr).mpr (extreme r hr k hn)
    by_cases a : n%9=4
    · exact lift 1 ((n-4)/9) (Or.inl rfl) (by norm_num; omega)
    by_cases b : n%9=5
    · exact lift 2 ((n-32)/9) (Or.inr rfl) (by norm_num; omega)
    exact ordinary n hn a b
  let cubes := (Finset.range 19464).image fun k : ℕ => k^3
  let pairs := cubes+cubes
  let missing := (Finset.range 7373170279851).filter fun n => ¬ ∃ s ∈ pairs, s ≤ n ∧ n-s ∈ pairs
  change missing.card=113936676 ∧ 7373170279850 ∈ missing at finiteCheck
  have eq : {n : ℕ | ¬ IsSum4Cubes n} = (missing : Set ℕ) := by
    ext n
    change ¬ IsSum4Cubes n ↔ n ∈ (Finset.range 7373170279851).filter _
    rw [Finset.mem_filter,Finset.mem_range]
    by_cases low : n ≤ 7373170279850
    · have iffS : IsSum4Cubes n ↔ ∃ s ∈ pairs, s ≤ n ∧ n-s ∈ pairs :=
        sieve low (by decide : 7373170279850 < (19464:ℕ)^3)
      rw [iffS]
      exact ⟨fun h => ⟨by omega,h⟩,And.right⟩
    · have covered := tail n (by omega)
      have outside : ¬ n < 7373170279851 := by omega
      simp only [covered,not_true_eq_false,outside,false_and]
  have last : 7373170279850 ∈ {n : ℕ | ¬ IsSum4Cubes n} := eq ▸ finiteCheck.2
  exact ⟨eq ▸ missing.finite_toSet,by rw [eq]; simpa using finiteCheck.1,last,tail⟩

end OMA.R_oeis_a022566_R1
