import OMAReductions.R_oeis_a200652_R1

-- Step oeis-a200652.R1.H1: hypothesis H1 of reduction oeis-a200652.R1
-- Credit: @mw079
-- H1 := for 433 < n <= 560 there is a twin prime pair (m, m + 2) with
--       n (n + 1) <= m + 2 and m < n (n + 1) + 2 n.
-- Proof: a table of the least such m for n = 434, ..., 560, checked by kernel evaluation with
-- trial division.

namespace OMA.P_oeis_a200652_R1_H1

/-- Trial division by every m with 2 <= m <= sqrt p. -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all fun m => decide (m < 2) || decide (p % m ≠ 0)

lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨of_decide_eq_true h2, fun m hm2 hms hdvd => ?_⟩
  have h3 := hall m (List.mem_range.mpr (Nat.lt_succ_of_le hms))
  rw [Bool.or_eq_true] at h3
  rcases h3 with h' | h'
  · exact absurd (of_decide_eq_true h') (by omega)
  · exact (of_decide_eq_true h') (Nat.mod_eq_zero_of_dvd hdvd)

/-- The least admissible m for n = 434, 435, ..., 560. -/
def tab : List ℕ := [
  188831, 189797, 190577, 191447, 192317, 193181, 194069, 195047, 195929, 196769, 197597, 198827,
  199487, 200381, 201209, 202061, 203207, 203909, 204791, 205661, 206639, 207479, 208391, 209357,
  210317, 211151, 212207, 213131, 213947, 215141, 215981, 216779, 217907, 218627, 219647, 220469,
  221399, 222347, 223337, 224909, 225161, 226199, 227111, 228197, 229247, 229937, 230939, 232049,
  232961, 233879, 234809, 235787, 236699, 237689, 238727, 239711, 240881, 241601, 242729, 243587,
  244637, 245519, 246611, 247529, 248639, 249539, 250499, 251609, 252827, 253607, 254729, 255587,
  256577, 257687, 258611, 259619, 260807, 261641, 262739, 263759, 264791, 265871, 266837, 267899,
  268841, 270029, 271127, 271967, 273059, 274121, 275129, 276371, 277259, 278489, 279479, 280409,
  281429, 282677, 283571, 284657, 285707, 287057, 287849, 288929, 290021, 291101, 292181, 293261,
  294311, 295439, 296507, 297809, 298679, 300149, 300929, 301991, 303089, 304151, 305351, 306419,
  307631, 308639, 309779, 310829, 312029, 313127, 314159]

def ok (n : ℕ) : Bool :=
  decide (n * (n + 1) ≤ tab.getD (n - 434) 0 + 2) &&
    decide (tab.getD (n - 434) 0 < n * (n + 1) + 2 * n) &&
    isPrimeB (tab.getD (n - 434) 0) && isPrimeB (tab.getD (n - 434) 0 + 2)

lemma all_ok : (List.range 561).all (fun n => decide (n < 434) || ok n) = true := by
  decide +kernel

end OMA.P_oeis_a200652_R1_H1

theorem OMA.solution : OMA.R_oeis_a200652_R1.H1 := by
  intro n hn hlo
  have h := List.all_eq_true.mp OMA.P_oeis_a200652_R1_H1.all_ok n (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (of_decide_eq_true h) (by omega)
  · unfold OMA.P_oeis_a200652_R1_H1.ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hp1⟩, hp2⟩ := h
    exact ⟨_, h1, h2, OMA.P_oeis_a200652_R1_H1.prime_of_isPrimeB hp1,
      OMA.P_oeis_a200652_R1_H1.prime_of_isPrimeB hp2⟩
