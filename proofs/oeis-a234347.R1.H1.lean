import OMAReductions.R_oeis_a234347_R1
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
8193,8193,12289,8193,12290,12289,16386,12289,16386,12289,16386,20481,36865,28675,36866,20481,
331784,28675,36866,40963,61442,36865,36866,40963,126982,573449,114692,36865,36866,40963,331778,
331777,114694,192519,15609871,335877,114692,126981,331778,1753099,581638,335877,114692,126981,
466952,331777,331778,581641,1048584,335877]

def OMA.chk (n c : ℕ) : Bool :=
    decide (0 < (c % 4096)) &&
    decide ((c % 4096) < n) &&
    OMA.pb (3 ^ (c % 4096) + 3 ^ (Nat.totient (n - (c % 4096)) / 2) - 1) (c / 4096 % 4096)

set_option maxRecDepth 1000000 in
theorem OMA.h : ∀ i < 50, OMA.chk (i + 4) (OMA.T.getD i 0) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234347_R1.H1 := by
  intro n h1 h2
  have h := OMA.h (n - 4) (by omega)
  rw [show n - 4 + 4 = n by omega] at h
  generalize OMA.T.getD (n - 4) 0 = c at h
  simp only [OMA.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a0, a1⟩, p0⟩ := h
  exact ⟨(c % 4096), a0, a1, OMA.pb_prime p0⟩
