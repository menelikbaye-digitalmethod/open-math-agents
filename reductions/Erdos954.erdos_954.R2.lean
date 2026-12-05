import FormalConjectures.ErdosProblems.«954»
import Mathlib

namespace OMA.R_Erdos954_erdos_954_R2

open Finset Filter Asymptotics Erdos954

/-- Prefixes and suffixes of a binary interval cost one whole interval per
level. An interior interval has at most one suffix and one prefix. -/
private theorem binary_bounds (F : ℕ → ℝ) (N : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (whole : ∀ r j : ℕ, (j+1)*2^r ≤ N → F ((j+1)*2^r) ≤ F (j*2^r)+K) :
    ∀ r j : ℕ, (j+1)*2^r ≤ N →
      (∀ x, j*2^r ≤ x → x ≤ (j+1)*2^r →
        F x ≤ F (j*2^r)+((r:ℝ)+1)*K ∧ F ((j+1)*2^r) ≤ F x+((r:ℝ)+1)*K) ∧
      (∀ x y, j*2^r ≤ x → x ≤ y → y ≤ (j+1)*2^r →
        F y ≤ F x+2*((r:ℝ)+1)*K) := by
  intro r
  induction r with
  | zero =>
    intro j hn
    have hw := whole 0 j hn
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul] at *
    constructor
    · intro x hl hu
      rcases (by omega : x=j ∨ x=j+1) with rfl|rfl <;> constructor <;> linarith
    · intro x y hl hxy hu
      rcases (by omega : x=y ∨ (x=j ∧ y=j+1)) with rfl|⟨rfl,rfl⟩ <;> linarith
  | succ r ih =>
    intro j hn
    let a := j*2^(r+1)
    let b := (2*j+1)*2^r
    let c := (j+1)*2^(r+1)
    have ha : (2*j)*2^r = a := by dsimp [a]; rw [pow_succ]; ring
    have hc : ((2*j+1)+1)*2^r = c := by dsimp [c]; rw [pow_succ]; ring
    have hab : a ≤ b := by dsimp [b]; rw [← ha]; exact Nat.mul_le_mul_right _ (by omega)
    have hbc : b ≤ c := by dsimp [b]; rw [← hc]; exact Nat.mul_le_mul_right _ (by omega)
    have hL := ih (2*j) (hbc.trans hn)
    have hR := ih (2*j+1) (by rw [hc]; exact hn)
    have wL := whole r (2*j) (hbc.trans hn)
    have wR := whole r (2*j+1) (by rw [hc]; exact hn)
    rw [ha] at hL wL
    rw [hc] at hR wR
    change F b ≤ F a+K at wL
    change F c ≤ F b+K at wR
    change (∀ x, a ≤ x → x ≤ c → F x ≤ F a+((r.succ:ℝ)+1)*K ∧
      F c ≤ F x+((r.succ:ℝ)+1)*K) ∧
      (∀ x y, a ≤ x → x ≤ y → y ≤ c → F y ≤ F x+2*((r.succ:ℝ)+1)*K)
    rw [Nat.cast_succ]
    constructor
    · intro x hl hu
      by_cases h : x ≤ b
      · obtain ⟨hp,hs⟩ := hL.1 x hl h
        constructor <;> linarith
      · obtain ⟨hp,hs⟩ := hR.1 x (le_of_not_ge h) hu
        constructor <;> linarith
    · intro x y hl hxy hu
      by_cases hy : y ≤ b
      · have := hL.2 x y hl hxy hy
        linarith
      by_cases hx : b ≤ x
      · have := hR.2 x y hx hxy hu
        linarith
      have hs := (hL.1 x hl (le_of_not_ge hx)).2
      have hp := (hR.1 y (le_of_not_ge hy) hu).1
      linarith

private theorem last_zero (E F : ℕ → ℝ) (e0 : E 0 = 0)
    (step : ∀ n, E (n+1) = max 0 (E n+F (n+1)-F n)) :
    ∀ n, 0 ≤ E n ∧ ∃ u ≤ n, E n = F n-F u := by
  intro n
  induction n with
  | zero => exact ⟨e0.ge, 0, le_rfl, by rw [e0,sub_self]⟩
  | succ n ih =>
    obtain ⟨_,u,hu,eq⟩ := ih
    rw [step]
    refine ⟨le_max_left _ _,?_⟩
    by_cases hp : 0 ≤ E n+F (n+1)-F n
    · exact ⟨u,by omega,by rw [max_eq_right hp,eq]; ring⟩
    · exact ⟨n+1,le_rfl,by rw [max_eq_left (le_of_not_ge hp),sub_self]⟩

/-- The greedy rule reflected at zero. B counts only positive pairs,
including a pair whose two entries agree. -/
def H1 : Prop := ∃ B : ℕ → ℕ,
  (∀ y, B y = ((range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ y)).card) ∧
  solutionCount 0 = 0 ∧ ∀ n,
    (solutionCount (n+1) : ℝ) - (n+1 : ℕ) =
      max 0 ((solutionCount n : ℝ)-n + (B (n+1) : ℝ)-B n-1)

/-- Only upper deviations for positive pairs in dyadic cells are needed.
The width of a cell is subtracted before the fourth-root allowance. -/
def H2 : Prop := ∀ B : ℕ → ℕ,
  (∀ y, B y = ((range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ y)).card) →
  ∀ ε > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ r j : ℕ, (j+1)*2^r ≤ 2*N →
      (B ((j+1)*2^r) : ℝ)-B (j*2^r)-(2:ℝ)^r ≤ C*(N:ℝ)^((1:ℝ)/4+ε)

theorem main : H1 → H2 → type_of% @Erdos954.erdos_954 := by
  rintro ⟨B,hB,hzero,recB⟩ bounds ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C,hC,hbd⟩ := bounds B hB δ hδ
  let F := fun n : ℕ => (B n : ℝ)-(n:ℝ)
  let E := fun n : ℕ => (solutionCount n : ℝ)-(n:ℝ)
  have z : E 0=0 := by simp [E,hzero]
  have step (n : ℕ) : E (n+1)=max 0 (E n+F (n+1)-F n) := by
    change (solutionCount (n+1):ℝ)-(n+1:ℕ) = _
    rw [recB]
    congr 1
    dsimp [E,F]
    push_cast
    ring
  let D := 1/δ/Real.log 2+2
  refine isBigO_iff.mpr ⟨2*D*C,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let r := Nat.log 2 n+1
  let K := C*(n:ℝ)^((1:ℝ)/4+δ)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hlog := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlen : (2:ℕ)^r ≤ 2*n := by dsimp [r]; rw [pow_succ]; omega
  have htop : n ≤ (2:ℕ)^r := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have whole (s j : ℕ) (hs : (j+1)*2^s ≤ 2*n) : F ((j+1)*2^s) ≤ F (j*2^s)+K := by
    have h := hbd n hn s j hs
    dsimp [F,K]
    push_cast
    nlinarith
  have tree := (binary_bounds F (2*n) K hk whole r 0 (by simpa using hlen)).2
  obtain ⟨hpos,u,hu,he⟩ := last_zero E F z step n
  have htree := tree u n (by simp) hu (by simpa using htop)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := Real.one_le_rpow hn' hδ.le
  have hl : (Nat.log 2 n : ℝ) ≤ Real.log (n:ℝ)/Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have hl' := div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div n hδ)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hh : (r:ℝ)+1 ≤ D*(n:ℝ)^δ := by
    dsimp [r,D]
    push_cast
    calc
      _ ≤ (n:ℝ)^δ/δ/Real.log 2+2*((n:ℝ)^δ) := by linarith
      _ = _ := by ring
  change ‖E n‖ ≤ _ * ‖(n:ℝ)^((1:ℝ)/4+ε)‖
  rw [Real.norm_eq_abs,abs_of_nonneg hpos,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    E n ≤ 2*((r:ℝ)+1)*K := by rw [he]; linarith
    _ ≤ 2*(D*(n:ℝ)^δ)*K := mul_le_mul_of_nonneg_right (by linarith) hk
    _ = 2*D*C*(n:ℝ)^((1:ℝ)/4+ε) := by
      have en : (1:ℝ)/4+ε = δ+((1:ℝ)/4+δ) := by dsimp [δ]; ring
      rw [en,Real.rpow_add (by positivity : 0<(n:ℝ))]
      dsimp [K]
      ring

end OMA.R_Erdos954_erdos_954_R2
