import OMAReductions.R_oeis_a234344_R1
import Mathlib

def OMA.np (q : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (q % (d + 1) != 0 || decide (q ≤ d + 1) || d == 0) && OMA.np q d

theorem OMA.np_spec (q : ℕ) : ∀ d, OMA.np q d = true → ∀ m, 2 ≤ m → m ≤ d → m < q → ¬ m ∣ q := by
  intro d
  induction d with
  | zero => intro _ m h2 hm; omega
  | succ d ih =>
    intro h m h2 hm hq hdvd
    simp only [OMA.np, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq, ne_eq] at h
    obtain ⟨h1, h3⟩ := h
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact ih h3 m h2 (by omega) hq hdvd
    · have := Nat.mod_eq_zero_of_dvd hdvd
      omega

theorem OMA.pr_prime (q r : ℕ) (h : 2 ≤ q ∧ q < (r + 1) * (r + 1) ∧ OMA.np q r = true) :
    q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m h2 hm => OMA.np_spec q r h.2.2 m h2 ?_ ?_⟩
  · have : Nat.sqrt q < r + 1 := Nat.sqrt_lt.2 h.2.1
    omega
  · have := Nat.sqrt_lt_self (by omega : 1 < q)
    omega

def OMA.pb (q r : ℕ) : Bool := decide (2 ≤ q) && decide (q < (r + 1) * (r + 1)) && OMA.np q r

theorem OMA.pb_prime {q r : ℕ} (h : OMA.pb q r = true) : q.Prime := by
  simp only [OMA.pb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact OMA.pr_prime q r ⟨h.1.1, h.1.2, h.2⟩

set_option maxRecDepth 1000000 in
def OMA.T : List ℕ := [
8195,8195,8196,8195,8196,8197,8198,8202,8200,8204,8202,12302,8204,16391,12302,12306,12306,16402,
12306,24592,16398,16408,16402,24591,16402,24600,24598,16414,16414,36879,16414,24606,24596,24606,
28694,32804,24600,65570,24606,32810,32810,32810,24606,65576,32810,90152,32810,69674,32810,65584]

def OMA.chk (n c : ℕ) : Bool :=
    decide (0 < (c % 4096)) &&
    decide ((c % 4096) < n) &&
    decide (Nat.totient (c % 4096) = 2 * (Nat.totient (c % 4096) / 2)) &&
    decide (Nat.totient (n - (c % 4096)) = 2 * (Nat.totient (n - (c % 4096)) / 2)) &&
    OMA.pb (2 ^ (Nat.totient (c % 4096) / 2) + 3 ^ (Nat.totient (n - (c % 4096)) / 2)) (c / 4096 % 4096)

set_option maxRecDepth 1000000 in
theorem OMA.h : ∀ i < 50, OMA.chk (i + 6) (OMA.T.getD i 0) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234344_R1.H1 := by
  intro n h1 h2
  have h := OMA.h (n - 6) (by omega)
  rw [show n - 6 + 6 = n by omega] at h
  generalize OMA.T.getD (n - 6) 0 = c at h
  simp only [OMA.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, p0⟩ := h
  exact ⟨(c % 4096), (Nat.totient (c % 4096) / 2), (Nat.totient (n - (c % 4096)) / 2), a0, a1, a2, a3, OMA.pb_prime p0⟩
