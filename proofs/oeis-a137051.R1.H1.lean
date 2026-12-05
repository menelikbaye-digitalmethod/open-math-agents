import OMAReductions.R_oeis_a137051_R1

/-!
# Seven decimal positions exclude all additional small-alphabet pairs
At depth k keep precisely the root residues whose square and fourth power have
allowed digits in all k low positions. The seven-position survivors all have
at least four distinct digits on one side. Small roots are checked separately.
-/
namespace SquarePalette
open OMA.S_oeis_a137051

private def atPos (k n : ℕ) := n/10^k%10
private def allowed (d : ℕ) : Bool := [1,4,5,8,9].contains d
private def ok (k r : ℕ) : Bool := allowed (atPos k (r^2)) && allowed (atPos k (r^4))
private def roots : ℕ → List ℕ
  | 0 => [0]
  | k+1 => (roots k).flatMap fun a =>
      ((List.range 10).map (fun d => a+10^k*d)).filter (ok k)

private lemma stable (k depth n e : ℕ) (h : k<depth) :
    atPos k ((n%10^depth)^e) = atPos k (n^e) := by
  have eq := ((Nat.mod_modEq n (10^depth)).pow e).of_dvd (Nat.pow_dvd_pow 10 (by omega : k+1≤depth))
  change _ % (10^(k+1)) = _ % (10^(k+1)) at eq
  rw [pow_succ] at eq
  simpa only [atPos,Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/10^k) eq

private lemma cover (k r : ℕ) (h : ∀ i<k, ok i r=true) : r%10^k ∈ roots k := by
  induction k with
  | zero => simp [roots,Nat.mod_one]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r%10^k,ih (fun i hi => h i (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r/10^k)%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by rw [pow_succ,Nat.mod_mul]⟩
    · simpa only [ok,stable k (k+1) r 2 (by omega),stable k (k+1) r 4 (by omega)] using h k (by omega)

private lemma atPos_mem (k n : ℕ) (hn : 10^k ≤ n) : atPos k n ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by simp at hn; omega)]
    simp [atPos]
  | succ k ih =>
    have hdiv : 10^k ≤ n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa [pow_succ] using hn)
    have pos : 0<10^(k+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]
    apply List.mem_cons_of_mem
    simpa only [atPos,Nat.div_div_eq_div_mul,pow_succ'] using ih (n/10) hdiv

private def low (k n : ℕ) := ((List.range k).map (fun i => atPos i n)).toFinset

private lemma low_subset (k n : ℕ) (hn : 10^k≤n) : low k n ⊆ (Nat.digits 10 n).toFinset := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  apply List.mem_toFinset.mpr
  exact atPos_mem i n (le_trans (Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hi; omega)) hn)

private lemma low_mod (k r e : ℕ) : low k ((r%10^k)^e)=low k (r^e) := by
  unfold low
  congr 1
  exact List.map_congr_left (fun i hi => stable i k r e (List.mem_range.mp hi))

private lemma root_mem (k r : ℕ) (hr : 10^k≤r^2) (hs : 10^k≤r^4)
    (a : UsesDigits (r^2)) (b : UsesDigits (r^4)) : r%10^k ∈ roots k := by
  apply cover
  intro i hi
  have le := Nat.pow_le_pow_right (n:=10) (by decide) (Nat.le_of_lt hi)
  have a' := a _ (atPos_mem i _ (le.trans hr))
  have b' := b _ (atPos_mem i _ (le.trans hs))
  simpa [ok,allowed,Finset.mem_insert,Finset.mem_singleton] using And.intro a' b'

private def clean (n : ℕ) := (Nat.digits 10 n).all allowed
private lemma clean_of {n : ℕ} (h : UsesDigits n) : clean n=true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa [allowed,Finset.mem_insert,Finset.mem_singleton] using h d hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma small_check : ∀ r ∈ (List.range 100 ++ roots 4),
    r≠0 → clean (r^2)=true → clean (r^4)=true → (Nat.digits 10 (r^4)).toFinset.card≤3 → r=1 ∨ r=3 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma seven_check : ∀ r ∈ roots 7, 3 < (low 7 (r^2)).card ∨ 3 < (low 7 (r^4)).card := by
  decide

theorem sparse : OMA.R_oeis_a137051_R1.H1 := by
  intro r hr ha hb hc hd
  by_cases h : r<10000
  · apply small_check r _ (by omega) (clean_of ha) (clean_of hb) hd
    by_cases h' : r<100
    · exact List.mem_append_left _ (List.mem_range.mpr h')
    · have h100 : 100≤r := by omega
      have h2 := Nat.pow_le_pow_left h100 2
      have h4 := Nat.pow_le_pow_left h100 4
      have hm := root_mem 4 r (by norm_num at *; omega) (by norm_num at *; omega) ha hb
      exact List.mem_append_right _ (by simpa [Nat.mod_eq_of_lt h] using hm)
  · have h10000 : 10000≤r := by omega
    have h2 : 10^7≤r^2 := (by decide : 10^7≤10000^2).trans (Nat.pow_le_pow_left h10000 2)
    have h4 : 10^7≤r^4 := (by decide : 10^7≤10000^4).trans (Nat.pow_le_pow_left h10000 4)
    have he := seven_check _ (root_mem 7 r h2 h4 ha hb)
    rw [low_mod,low_mod] at he
    have := Finset.card_le_card (low_subset _ _ h2)
    have := Finset.card_le_card (low_subset _ _ h4)
    omega
end SquarePalette

/-!
The full five-digit alphabet has a different behavior. Starting with the
compatible suffixes 441 and 481, each state reaches a fork with two viable
children, and each state lifts to simultaneous square and fourth-power
residues. Hence an argument from trailing digits alone cannot terminate.
-/

namespace SquareDigits

def digit (n : ℕ) : Prop := n=1 ∨ n=4 ∨ n=5 ∨ n=8 ∨ n=9
instance (n : ℕ) : Decidable (digit n) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- The square ends in r and its fourth power ends in s, with p the next place value. -/
structure State where
  p : ℕ
  r : ℕ
  s : ℕ
  q : ℕ

def total (x : State) (d : ℕ) := x.q + 2*x.r*d + x.p*d^2
def extend (x : State) (d : ℕ) : State :=
  ⟨10*x.p, x.r+x.p*d, x.s+x.p*(total x d%10), total x d/10⟩
def Legal (x : State) (d : ℕ) : Prop := digit d ∧ digit (total x d%10)

inductive Reach (x : State) : State → Prop
  | refl : Reach x x
  | step {y : State} : Reach x y → ∀ d, Legal y d → Reach x (extend y d)

end SquareDigits

namespace SquareDigits

end SquareDigits

theorem OMA.solution : OMA.R_oeis_a137051_R1.H1 := SquarePalette.sparse
