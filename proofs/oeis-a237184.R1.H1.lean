import OMAReductions.R_oeis_a237184_R1
import Mathlib

namespace OMA.A237184

def c (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => c n k + if n.Coprime k then 1 else 0

theorem te (n : ℕ) : n.totient = c n n := by
  have h : ∀ k, c n k = ∑ a ∈ Finset.range k, if n.Coprime a then 1 else 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl
  rw [h, Nat.totient_eq_card_coprime, Finset.card_filter]

def pb (x : ℕ) : Bool := 1 < x && x < 1024 && (List.range 32).all fun m => m < 2 || x ≤ m || x % m != 0

theorem pp {x : ℕ} (h : pb x) : x.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
  have := hm.two_le
  rcases h3 x.minFac (by nlinarith) with (h4 | h4) | h4
  · omega
  · nlinarith
  · exact h4 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

def L : List ℕ := [23,97,197,271,139,89,61,263,11,19,151,17,283,83,101,251,43,103,269,277,13,53,317,383,211,67,199,331,401,167,479,577,557,37,163,79,137,547,241,433,541,593,41,227,397,487,521]

def B : ℕ := 49205619219225171248434039702289947592881738963992118377931650896549478609182045402500172177170325849300125384506341510024042272444122715234674374701374203635762483472434439701648008953967614706040346371294048525210119317672

theorem hA : L.all (fun p => pb p && pb (c (p + 1) (p + 1) - 1)) = true := by decide +kernel

theorem hB : (List.range 1024).all (fun q => !B.testBit q || pb q && pb (c (q - 1) (q - 1) + 1)) = true := by decide +kernel

theorem hS : (List.range' 24 1000).all (fun n => L.any fun p => B.testBit (n - (1 + n % 2) * p)) = true := by decide +kernel

end OMA.A237184

open OMA.A237184 in
theorem OMA.solution : OMA.R_oeis_a237184_R1.H1 := by
  intro n h0 h1
  obtain ⟨p, hp, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 hS n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  have a := List.all_eq_true.1 hA p hp
  have b := List.all_eq_true.1 hB _ (List.mem_range.2 (show n - (1 + n % 2) * p < 1024 by omega))
  simp only [h2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at a b
  have := (pp b.1).two_le
  exact ⟨p, _, pp a.1, pp b.1, by omega, by rw [te]; exact pp a.2, by rw [te]; exact pp b.2⟩
