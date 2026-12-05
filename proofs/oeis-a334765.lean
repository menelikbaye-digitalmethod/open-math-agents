import OMAStatements.S_oeis_a334765
import Mathlib.Tactic

/-! A334765: mod 3 / mod 4 argument excludes runs of four; a kernel-checked blockwise count over [0, 32770) gives the rest. -/

open OMA.S_oeis_a334765

lemma o1 (n : ℕ) : (Nat.digits 2 n).sum = n%2 + (Nat.digits 2 (n/2)).sum := by
  cases n <;> simp

lemma b1 (n : ℕ) : balancedSum n = n - 3*((n+1)/3 : ℕ) + balancedSum ((n+1)/3) := by
  rcases n with _|n
  norm_num
  rw [balancedSum]
  simp

lemma st (m : ℕ) (a : digitMatch m = true) (b : digitMatch (m+1) = true) : m%3=1 ∨ m%4=3 := by
  by_contra!
  simp only [digitMatch, decide_eq_true_eq] at a b
  rw [b1, o1, o1] at a
  rw [b1, o1, o1, show (m+1+1)/3 = (m+1)/3 by omega, show (m+1)/2/2 = m/2/2 by omega] at b
  omega

def B : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n => n%2 + B d (n/2)

def T : ℕ → ℕ → ℤ
  | 0, _ => 0
  | d+1, n => n - 3*((n+1)/3 : ℕ) + T d ((n+1)/3)

lemma bd (d n : ℕ) (h : n<2^d) : B d n = (Nat.digits 2 n).sum ∧ T d n = balancedSum n := by
  induction d generalizing n with
  | zero => simp_all [B, T, balancedSum]
  | succ d ih => simp [B, T, o1 n, b1 n, ih (n/2) (by omega), ih ((n+1)/3) (by omega)]

def F (n : ℕ) : Bool := decide ((B 16 n : ℤ) = -T 16 n)

lemma fe (n : ℕ) (h : n<65536) : F n = digitMatch n := by
  simp only [F, bd 16 n h, digitMatch]

def R (n : ℕ) := F n && F (n+1) && F (n+2)

def K (f : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => if f s then 1 else 0
  | d+1 => K f s d + K f (s + 2^d) d

lemma cb (f : ℕ → Bool) (s d : ℕ) :
    (List.range (s+2^d)).countP f = (List.range s).countP f + K f s d := by
  induction d generalizing s with
  | zero => simp [K, List.range_add]
  | succ d ih => rw [pow_succ, mul_two, ← add_assoc, ih, ih, K, add_assoc]

def C (n t : ℕ) := (List.range n).countP F = t ∧ (List.range n).countP R = 0

lemma X {s c : ℕ} (t : ℕ) (a : C s c) (v : c + K F s 10 = t ∧ K R s 10 = 0 := by decide +kernel) :
    C (s+2^10) t :=
  ⟨by rw [cb, a.1, v.1], by rw [cb, a.2, v.2]⟩

lemma c0 : C 2 1 := ⟨by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma cc : C 32770 115 :=
  X 115 (X 114 (X 111 (X 106 (X 102 (X 102 (X 102 (X 102 (X 101 (X 101 (X 101 (X 100 (X 100 (X 100 (X 97 (X 96 (X 65 (X 65 (X 65 (X 64 (X 59 (X 57 (X 46 (X 39 (X 39 (X 39 (X 38 (X 37 (X 26 (X 20 (X 19 (X 8 c0)))))))))))))))))))))))))))))))

theorem OMA.solution : type_of% @OMA.S_oeis_a334765.main :=
  ⟨fun n hm => by
    have := st (n+0) (hm 0) (hm 1)
    have := st (n+1) (hm 1) (hm 2)
    have := st (n+2) (hm 2) (hm 3)
    omega,
   fun i => by rw [← fe _ (by omega)]; revert i; decide +kernel,
   fun n hm => List.countP_eq_zero.1 cc.2 n (List.mem_range.2 n.2) (by
     have h (i : Fin 3) := (fe _ (by omega)).trans (hm i)
     simpa [R] using And.intro (And.intro (h 0) (h 1)) (h 2)),
   (List.countP_congr fun n hn => by rw [fe n (by simp at hn; omega)]).trans cc.1⟩
