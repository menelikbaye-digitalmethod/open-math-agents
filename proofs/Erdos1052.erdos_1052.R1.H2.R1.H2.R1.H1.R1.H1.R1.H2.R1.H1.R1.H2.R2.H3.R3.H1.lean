import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3

-- Credit: @ptc-prover-bot

/-!
Finite check. Trial division up to 356 lists the 238 primes z in [41249, 63472] with z = 1 mod 3
and 2z - 1 prime (list Z, generated and checked by study/E12_gen/gen_wief.py). For every ordered
pair z, t of distinct entries the kernel evaluates t ^ (z - 1) - 1 modulo z * z with GMP
arithmetic (decide +kernel) and finds it nonzero.
-/

namespace E12R1052W

def Z : List ℕ := [41281, 41491, 41539, 41611, 41617, 41719, 41809, 41851, 41887, 42061, 42157, 42337, 42349, 42397, 42457, 42649, 42667, 42727, 42859, 42967, 43177, 43207, 43591, 43627, 43669, 43711, 43717, 43759, 43777, 43987, 44059, 44089, 44119, 44131, 44257, 44371, 44449, 44497, 44647, 44917, 44959, 45061, 45541, 45691, 45697, 45757, 45979, 46021, 46279, 46381, 46411, 46447, 46471, 46549, 46567, 46747, 46819, 46957, 47017, 47059, 47137, 47161, 47221, 47287, 47389, 47419, 47497, 47629, 47659, 47701, 47791, 47809, 47857, 47869, 48049, 48079, 48091, 48247, 48259, 48487, 48541, 48589, 48751, 48781, 48889, 48907, 49009, 49369, 49477, 49639, 49789, 49831, 49939, 50077, 50119, 50311, 50581, 50587, 50599, 50647, 50671, 50767, 50821, 50989, 51001, 51031, 51061, 51109, 51151, 51169, 51199, 51217, 51241, 51421, 51439, 51679, 51787, 51829, 51907, 51991, 52027, 52057, 52081, 52237, 52387, 52627, 52639, 52807, 52837, 52957, 52999, 53017, 53149, 53161, 53269, 53377, 53401, 53479, 53527, 53551, 53569, 53791, 53857, 53881, 53887, 54151, 54277, 54319, 54601, 54679, 54721, 54727, 54799, 54949, 55009, 55117, 55219, 55291, 55411, 55441, 55609, 55819, 55849, 55987, 56131, 56149, 56311, 56509, 56671, 56779, 57037, 57097, 57139, 57301, 57331, 57457, 57487, 57529, 57559, 57601, 57781, 57829, 57847, 57991, 58057, 58129, 58147, 58171, 58231, 58417, 58441, 58477, 58567, 58687, 58771, 58789, 58921, 59029, 59107, 59149, 59341, 59359, 59617, 59779, 59809, 59887, 60091, 60139, 60289, 60331, 60661, 60679, 60727, 60811, 60961, 61027, 61381, 61417, 61561, 61609, 61687, 61717, 61729, 61819, 61879, 61909, 61927, 61987, 62011, 62347, 62869, 62971, 63199, 63211, 63241, 63247, 63367, 63391]

def td (w : ℕ) : Bool := (List.range' 2 355).all (fun d => decide (w < d * d) || w % d != 0)

/-- Binary modular power with fuel: `pm m f b e = b ^ e % m` when `e < 2 ^ f`. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e => if e = 0 then 1 % m else
      if e % 2 = 1 then pm m f (b * b % m) (e / 2) * b % m else pm m f (b * b % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have hrec := ih (b * b % m) (e / 2) he2
    have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]
      congr 1
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · simp only [pm, h0, if_false]
      rw [hrec, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1, hsplit, h1, pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have h1' : e % 2 = 0 := by omega
        rw [if_neg h1, hsplit, h1', pow_zero, mul_one]

def okp (z t : ℕ) : Bool := z == t || pm (z * z) 20 t (z - 1) != 1

def Z0 : List ℕ := [41281, 41491, 41539, 41611, 41617, 41719, 41809, 41851, 41887, 42061, 42157, 42337, 42349, 42397, 42457, 42649, 42667, 42727, 42859, 42967, 43177, 43207, 43591, 43627, 43669, 43711, 43717, 43759, 43777, 43987]

theorem pairs0 : Z0.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z1 : List ℕ := [44059, 44089, 44119, 44131, 44257, 44371, 44449, 44497, 44647, 44917, 44959, 45061, 45541, 45691, 45697, 45757, 45979, 46021, 46279, 46381, 46411, 46447, 46471, 46549, 46567, 46747, 46819, 46957, 47017, 47059]

theorem pairs1 : Z1.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z2 : List ℕ := [47137, 47161, 47221, 47287, 47389, 47419, 47497, 47629, 47659, 47701, 47791, 47809, 47857, 47869, 48049, 48079, 48091, 48247, 48259, 48487, 48541, 48589, 48751, 48781, 48889, 48907, 49009, 49369, 49477, 49639]

theorem pairs2 : Z2.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z3 : List ℕ := [49789, 49831, 49939, 50077, 50119, 50311, 50581, 50587, 50599, 50647, 50671, 50767, 50821, 50989, 51001, 51031, 51061, 51109, 51151, 51169, 51199, 51217, 51241, 51421, 51439, 51679, 51787, 51829, 51907, 51991]

theorem pairs3 : Z3.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z4 : List ℕ := [52027, 52057, 52081, 52237, 52387, 52627, 52639, 52807, 52837, 52957, 52999, 53017, 53149, 53161, 53269, 53377, 53401, 53479, 53527, 53551, 53569, 53791, 53857, 53881, 53887, 54151, 54277, 54319, 54601, 54679]

theorem pairs4 : Z4.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z5 : List ℕ := [54721, 54727, 54799, 54949, 55009, 55117, 55219, 55291, 55411, 55441, 55609, 55819, 55849, 55987, 56131, 56149, 56311, 56509, 56671, 56779, 57037, 57097, 57139, 57301, 57331, 57457, 57487, 57529, 57559, 57601]

theorem pairs5 : Z5.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z6 : List ℕ := [57781, 57829, 57847, 57991, 58057, 58129, 58147, 58171, 58231, 58417, 58441, 58477, 58567, 58687, 58771, 58789, 58921, 59029, 59107, 59149, 59341, 59359, 59617, 59779, 59809, 59887, 60091, 60139, 60289, 60331]

theorem pairs6 : Z6.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

def Z7 : List ℕ := [60661, 60679, 60727, 60811, 60961, 61027, 61381, 61417, 61561, 61609, 61687, 61717, 61729, 61819, 61879, 61909, 61927, 61987, 62011, 62347, 62869, 62971, 63199, 63211, 63241, 63247, 63367, 63391]

theorem pairs7 : Z7.all (fun z => Z.all (fun t => okp z t)) = true := by decide +kernel

theorem Z_split : ∀ z ∈ Z, z ∈ Z0 ∨ z ∈ Z1 ∨ z ∈ Z2 ∨ z ∈ Z3 ∨ z ∈ Z4 ∨ z ∈ Z5 ∨ z ∈ Z6 ∨ z ∈ Z7 := by
  decide +kernel

theorem cert : (List.range 7408).all (fun j => !(td (3 * (13750 + j) + 1) && td (2 * (3 * (13750 + j) + 1) - 1)) || Z.contains (3 * (13750 + j) + 1)) = true := by
  decide +kernel

theorem td_of_prime {p : ℕ} (hp : p.Prime) : td p = true := by
  unfold td
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range'_1] at hd
  by_contra h
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_not] at h
  obtain ⟨h1, h2⟩ := h
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
  rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
  · omega
  · subst h3
    nlinarith

theorem memZ (z : ℕ) (h1 : 41249 ≤ z) (h2 : z ≤ 63472) (h3 : z % 3 = 1) (hz : z.Prime)
    (h2z : (2 * z - 1).Prime) : z ∈ Z := by
  have hc := List.all_eq_true.mp cert ((z - 1) / 3 - 13750) (List.mem_range.mpr (by omega))
  have hw : 3 * (13750 + ((z - 1) / 3 - 13750)) + 1 = z := by omega
  rw [hw, td_of_prime hz, td_of_prime h2z] at hc
  simpa [List.contains_iff_mem] using hc

theorem main_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3.H1 := by
  intro z t hz1 hz2 hz3 hzp h2z ht1 ht2 ht3 htp h2t hne hdvd
  have hzZ := memZ z hz1 hz2 hz3 hzp h2z
  have htZ := memZ t ht1 ht2 ht3 htp h2t
  have key : okp z t = true := by
    rcases Z_split z hzZ with h | h | h | h | h | h | h | h
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs0 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs1 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs2 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs3 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs4 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs5 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs6 z h) t htZ
    · exact List.all_eq_true.mp (List.all_eq_true.mp pairs7 z h) t htZ
  unfold okp at key
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at key
  rcases key with h | h
  · exact hne h
  · apply h
    have hzz : 1 < z * z := by nlinarith
    have hpos : 1 ≤ t ^ (z - 1) := Nat.one_le_pow _ _ (by omega)
    have hmod : 1 % (z * z) = t ^ (z - 1) % (z * z) :=
      (Nat.modEq_iff_dvd' hpos).mpr (by rw [← pow_two]; exact hdvd)
    have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [pm_eq (z * z) 20 t (z - 1) (by omega), ← hmod]
    exact Nat.mod_eq_of_lt hzz

end E12R1052W

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3.H1 := E12R1052W.main_proof

