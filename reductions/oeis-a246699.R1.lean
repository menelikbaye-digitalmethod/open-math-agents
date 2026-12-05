import OMAStatements.S_oeis_a246699
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Squarefree

namespace OMA.R_oeis_a246699_R1
open Finset OMA.S_oeis_a246699

/-- Prime indices surviving the periodic sieve and every small-prime carry test
eventually have a large prime square among the numerator factors. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → n.Prime →
  (∀ p ∈ ({3,5} : Finset ℕ), let r := n%900
    r%p ≤ (2^r-1)%p ∨ r%(p^2) ≤ (2^r-1)%(p^2)) →
  (¬ ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
    (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j)) →
  ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ 2^n-1-d

/-- For squarefree composite indices without a large-square multiple in the
short interval, find two borrows at the same small prime. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → Squarefree n → ¬ n.Prime →
  (∀ p ∈ ({3,5} : Finset ℕ), let r := n%900
    r%p ≤ (2^r-1)%p ∨ r%(p^2) ≤ (2^r-1)%(p^2)) →
  (¬ ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ 2^n-1-d) →
  ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
    (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j)

lemma borrow {M n D : ℕ} (hn : n≤M) (lt : M%D < n%D) : D≤n%D+(M-n)%D := by
  by_contra! h
  have e : (n+(M-n))%D=n%D+(M-n)%D := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt h]
  rw [Nat.add_sub_of_le hn] at e
  omega

lemma two_borrows {M n p i j : ℕ} (hn : n≤M) (hp : p.Prime)
    (hi : 0 < i) (hij : i < j) (bi : M%(p^i) < n%(p^i)) (bj : M%(p^j) < n%(p^j)) :
    ¬ Squarefree (M.choose n) := by
  intro h
  let b := Nat.log p M+j+1
  let carries := (Ico 1 b).filter fun t => p^t ≤ n%(p^t)+(M-n)%(p^t)
  have fac : (M.choose n).factorization p=carries.card :=
    Nat.factorization_choose hp hn (by dsimp [b]; omega)
  have sub : ({i,j} : Finset ℕ) ⊆ carries := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,by dsimp [b]; omega⟩,borrow hn bi⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,borrow hn bj⟩
  have lower := card_le_card sub
  simp [ne_of_lt hij] at lower
  have upper := h.natFactorization_le_one p
  omega

lemma window {M n p d : ℕ} (hn : n≤M) (hp : p.Prime) (large : n < p)
    (hd : d < n) (div : p^2 ∣ M-d) : ¬ Squarefree (M.choose n) := by
  have rep : M ≡ d [MOD p^2] := by
    obtain ⟨a,ha⟩ := div
    have e : M=d+p^2*a := by omega
    simp [e,Nat.ModEq,Nat.add_mod]
  have rep₁ := rep.of_dvd (show p ∣ p^2 by simp [pow_two])
  have hn₂ : n < p^2 := by nlinarith [hp.two_le]
  have b₁ : M%p < n%p := by
    change M%p=d%p at rep₁
    rwa [rep₁,Nat.mod_eq_of_lt (by omega : d < p),Nat.mod_eq_of_lt large]
  have b₂ : M%(p^2) < n%(p^2) := by
    change M%(p^2)=d%(p^2) at rep
    rwa [rep,Nat.mod_eq_of_lt (by omega : d < p^2),Nat.mod_eq_of_lt hn₂]
  exact two_borrows hn hp (i:=1) (j:=2) (by decide) (by decide) (by simpa using b₁) b₂

lemma periodic {p : ℕ} (cycle : 2^900 ≡ 1 [MOD p^2]) (n : ℕ) :
    2^n-1 ≡ 2^(n%900)-1 [MOD p^2] := by
  apply Nat.ModEq.sub_right Nat.one_le_two_pow Nat.one_le_two_pow
  have h := cycle.pow (n/900)
  calc 2^n = 2^(n%900) * (2^900)^(n/900) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
       _ ≡ 2^(n%900) * 1^(n/900) [MOD p^2] := h.mul_left _
       _ = 2^(n%900) := by simp

set_option maxRecDepth 10000 in
lemma survives {n : ℕ} (h : Squarefree ((2^n-1).choose n)) :
    ∀ p ∈ ({3,5} : Finset ℕ), let r := n%900
      r%p ≤ (2^r-1)%p ∨ r%(p^2) ≤ (2^r-1)%(p^2) := by
  intro p hp
  have props : p.Prime ∧ p^2 ∣ 900 ∧ 2^900 ≡ 1 [MOD p^2] := by
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide +kernel
  obtain ⟨prime,div,cycle⟩ := props
  have div₁ : p ∣ p^2 := by simp [pow_two]
  have h₂ := periodic cycle n
  have h₁ := h₂.of_dvd div₁
  have kn : n≤2^n-1 := by have := n.lt_two_pow_self; omega
  dsimp only
  rw [Nat.mod_mod_of_dvd _ (div₁.trans div),Nat.mod_mod_of_dvd _ div]
  change _%p=_%p at h₁
  change _%(p^2)=_%(p^2) at h₂
  rw [← h₁,← h₂]
  by_contra! b
  exact two_borrows kn prime (i:=1) (j:=2) (by decide) (by decide) (by simpa using b.1) b.2 h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- The first two borrow positions eliminate 425 residue classes per period. -/
lemma excluded_classes : ((List.range 900).countP (fun r =>
  decide (((2^r-1)%3 < r%3 ∧ (2^r-1)%9 < r%9) ∨ ((2^r-1)%5 < r%5 ∧ (2^r-1)%25 < r%25))))=425 := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246699.main := by
  rintro ⟨B,hp⟩ ⟨C,hc⟩
  apply (Set.finite_le_nat (max B C)).subset
  intro n hn
  obtain ⟨sq,sc⟩ := hn
  change n ≤ max B C
  by_contra! large
  have kn : n≤2^n-1 := by have := n.lt_two_pow_self; omega
  have noSmall : ¬ ∃ p i j : ℕ, p.Prime ∧ p≤n ∧ 0 < i ∧ i < j ∧
      (2^n-1)%(p^i) < n%(p^i) ∧ (2^n-1)%(p^j) < n%(p^j) := by
    rintro ⟨p,i,j,prime,_,hi,hij,bi,bj⟩
    exact two_borrows kn prime hi hij bi bj sc
  have noLarge : ¬ ∃ p d : ℕ, p.Prime ∧ n < p ∧ d < n ∧ p^2 ∣ 2^n-1-d := by
    rintro ⟨p,d,prime,more,hd,div⟩
    exact window kn prime more hd div sc
  by_cases prime : n.Prime
  · exact noLarge (hp n (lt_of_le_of_lt (le_max_left _ _) large) prime (survives sc) noSmall)
  · exact noSmall (hc n (lt_of_le_of_lt (le_max_right _ _) large) sq prime (survives sc) noLarge)

end OMA.R_oeis_a246699_R1
