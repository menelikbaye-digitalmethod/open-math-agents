import FormalConjectures.GreensOpenProblems.«31»
import Mathlib

/-!
The vector-valued smoothing method of Hou and Zhao (arXiv:2607.01169) with the original
13-kernel certificate, giving coefficient 0.9434 for sufficiently large Sidon sets.
The kernels are uniform on centered intervals. The energy bound counts collisions
of translated intervals, assigning each off-diagonal collision to its two offsets.
-/

namespace OMA.Green31Upper

open Finset Filter

-- Integer boundary weights with denominator 50000, by kernel and distance.
private def rows : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80946,
    80948, 85176, 85178, 89404, 89406, 93628, 93631, 97846, 97849, 102060, 102063, 28933, 28934, 30759,
    30760, 32997, 32997, 35594, 35595, 38512, 38513, 41854, 41855, 41915, 41916, 44300, 44300, 46740,
    46741, 49279, 49280, 51952, 51953, 54739, 54741, 58281, 58283, 56928, 56930, 55275, 55278, 53355,
    53358, 51197, 51199, 48741, 48742, 45520, 45521, 46516, 46515, 47458, 47456, 48308, 48306, 49030,
    49029, 49589, 49588, 49888, 49888, 50347, 50348, 50697, 50700, 50933, 50936, 51041, 51046, 51008,
    51015, 50823, 50833, 50402, 50415, 50036, 50047, 49734, 49734, 49509, 49499, 49382, 49369, 49383,
    49367, 49582, 49562, 49744, 49724, 49896, 49896, 50041, 50050, 50156, 50165, 50230, 50239, 50287,
    50297, 50299],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69382, 69384,
    73008, 73010, 76632, 76634, 80253, 80255, 83868, 83870, 87480, 87483, 94182, 94185, 29990, 29991,
    31907, 31908, 34130, 34131, 36625, 36626, 39487, 39488, 42629, 42630, 43161, 43162, 45605, 45606,
    48087, 48088, 50646, 50647, 53396, 53398, 56710, 56712, 56029, 56031, 55012, 55015, 53757, 53760,
    52290, 52292, 50644, 50646, 48808, 48809, 45944, 45944, 46896, 46895, 47785, 47784, 48583, 48582,
    49266, 49265, 49791, 49791, 50081, 50082, 50480, 50482, 50763, 50766, 50926, 50930, 50961, 50967,
    50849, 50858, 50522, 50533, 50213, 50224, 49937, 49938, 49706, 49698, 49539, 49530, 49457, 49446,
    49458, 49444, 49649, 49632, 49817, 49808, 49969, 49969, 50093, 50101, 50184, 50192, 50233, 50241,
    50264, 50297],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60710, 60711, 63882,
    63884, 67053, 67055, 70221, 70223, 73385, 73387, 76545, 76547, 82409, 82412, 86951, 86953, 31091,
    31092, 33035, 33036, 35216, 35217, 37714, 37715, 40461, 40462, 43630, 43631, 44446, 44446, 46925,
    46926, 49432, 49433, 52073, 52075, 55289, 55290, 54936, 54938, 54465, 54468, 53717, 53720, 52775,
    52777, 51670, 51671, 50465, 50466, 48768, 48768, 46348, 46348, 47252, 47251, 48091, 48090, 48845,
    48844, 49483, 49483, 49973, 49973, 50231, 50232, 50564, 50567, 50778, 50782, 50870, 50876, 50828,
    50836, 50582, 50593, 50341, 50351, 50105, 50107, 49887, 49881, 49707, 49700, 49585, 49577, 49513,
    49503, 49532, 49520, 49725, 49717, 49891, 49883, 50023, 50023, 50125, 50132, 50192, 50199, 50219,
    50248, 50260],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53964, 53966, 56784, 56785,
    59603, 59604, 62419, 62421, 65231, 65233, 68040, 68042, 73253, 73255, 77290, 77292, 81600, 81602,
    32184, 32185, 34122, 34122, 36340, 36341, 38778, 38778, 41592, 41593, 44720, 44721, 45748, 45749,
    48250, 48251, 50835, 50837, 53902, 53904, 53869, 53871, 53667, 53670, 53375, 53377, 52848, 52850,
    52170, 52171, 51396, 51398, 50245, 50246, 48813, 48813, 46725, 46725, 47583, 47583, 48379, 48378,
    49085, 49085, 49679, 49678, 50117, 50118, 50334, 50336, 50600, 50603, 50745, 50750, 50762, 50769,
    50593, 50602, 50415, 50424, 50231, 50233, 50042, 50037, 49868, 49863, 49729, 49723, 49620, 49613,
    49573, 49564, 49613, 49608, 49801, 49794, 49948, 49941, 50060, 50060, 50139, 50145, 50184, 50210,
    50220, 50241],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 48568, 48569, 51106, 51107, 53642,
    53644, 56177, 56179, 58708, 58709, 61236, 61238, 65928, 65929, 69561, 69562, 73440, 73442, 77533,
    77535, 33247, 33248, 35243, 35244, 37435, 37435, 39963, 39964, 42776, 42777, 45865, 45866, 47058,
    47059, 49632, 49633, 52605, 52607, 52764, 52766, 52834, 52837, 52765, 52768, 52627, 52629, 52296,
    52298, 51874, 51875, 51106, 51106, 50138, 50139, 48906, 48907, 47076, 47076, 47893, 47893, 48642,
    48641, 49301, 49300, 49838, 49839, 50221, 50223, 50389, 50391, 50588, 50592, 50660, 50667, 50557,
    50566, 50442, 50450, 50309, 50310, 50162, 50158, 50009, 50005, 49872, 49867, 49747, 49741, 49664,
    49657, 49641, 49639, 49693, 49688, 49862, 49855, 49989, 49982, 50079, 50079, 50137, 50161, 50189,
    50208, 50204],
  [0, 0, 0, 0, 0, 0, 0, 0, 44153, 44154, 46460, 46461, 48766, 48767,
    51070, 51072, 53371, 53372, 55669, 55671, 59934, 59936, 63237, 63239, 66764, 66766, 70485, 70487,
    74377, 74379, 34346, 34347, 36338, 36339, 38635, 38635, 41188, 41189, 43994, 43995, 47045, 47046,
    48422, 48424, 51350, 51352, 51688, 51690, 51923, 51925, 52090, 52092, 52141, 52143, 52145, 52147,
    52016, 52017, 51566, 51567, 50930, 50931, 50102, 50103, 49027, 49028, 47404, 47404, 48176, 48176,
    48878, 48877, 49480, 49481, 49958, 49960, 50282, 50284, 50397, 50401, 50525, 50531, 50483, 50491,
    50423, 50431, 50342, 50344, 50238, 50235, 50121, 50118, 50000, 49996, 49875, 49871, 49775, 49770,
    49718, 49717, 49711, 49709, 49757, 49753, 49906, 49900, 50012, 50007, 50083, 50099, 50146, 50163,
    50177, 50200],
  [0, 0, 0, 0, 0, 0, 0, 40473, 40474, 42588, 42589, 44702, 44703, 46814,
    46816, 48923, 48925, 51030, 51032, 54940, 54941, 57967, 57969, 61200, 61202, 64611, 64613, 68179,
    68181, 71957, 71959, 35424, 35425, 37529, 37530, 39868, 39869, 42437, 42437, 45232, 45233, 48297,
    48298, 50098, 50100, 50614, 50615, 51007, 51009, 51317, 51319, 51574, 51576, 51740, 51742, 51901,
    51902, 51722, 51723, 51367, 51367, 50831, 50832, 50114, 50114, 49165, 49165, 47704, 47704, 48432,
    48431, 49078, 49078, 49620, 49621, 50036, 50037, 50298, 50302, 50355, 50361, 50374, 50381, 50367,
    50374, 50333, 50335, 50275, 50272, 50195, 50192, 50103, 50100, 49992, 49989, 49890, 49886, 49815,
    49815, 49775, 49774, 49769, 49767, 49807, 49803, 49935, 49929, 50021, 50031, 50095, 50106, 50139,
    50159, 50160],
  [0, 0, 0, 0, 0, 0, 37360, 37361, 39312, 39313, 41264, 41265, 43213, 43215,
    45160, 45161, 47105, 47106, 50714, 50715, 53508, 53510, 56493, 56494, 59641, 59643, 62934, 62936,
    66422, 66424, 70059, 70061, 36595, 36595, 38753, 38754, 41122, 41123, 43699, 43700, 46527, 46528,
    49853, 49855, 49515, 49517, 50068, 50070, 50518, 50520, 50900, 50902, 51248, 51249, 51546, 51547,
    51638, 51639, 51526, 51527, 51242, 51243, 50785, 50786, 50157, 50158, 49306, 49307, 47976, 47977,
    48650, 48651, 49238, 49239, 49717, 49719, 50070, 50073, 50267, 50272, 50229, 50236, 50275, 50281,
    50288, 50290, 50272, 50269, 50232, 50229, 50173, 50170, 50088, 50085, 49997, 49994, 49918, 49919,
    49861, 49861, 49824, 49823, 49814, 49812, 49841, 49837, 49949, 49958, 50038, 50043, 50093, 50107,
    50126, 50150],
  [0, 0, 0, 0, 0, 34691, 34692, 36504, 36505, 38316, 38317, 40127, 40128, 41934,
    41935, 43740, 43742, 47091, 47093, 49686, 49688, 52457, 52459, 55381, 55382, 58439, 58441, 61678,
    61679, 65055, 65056, 68672, 68673, 37797, 37798, 39997, 39998, 42388, 42389, 45011, 45012, 48099,
    48100, 49329, 49331, 49087, 49089, 49681, 49683, 50188, 50190, 50645, 50647, 51102, 51103, 51327,
    51328, 51462, 51463, 51399, 51399, 51170, 51171, 50778, 50779, 50218, 50218, 49445, 49445, 48212,
    48213, 48829, 48830, 49355, 49357, 49772, 49774, 50057, 50062, 50156, 50162, 50147, 50153, 50209,
    50210, 50234, 50232, 50232, 50230, 50209, 50206, 50154, 50151, 50085, 50083, 50015, 50016, 49953,
    49954, 49899, 49899, 49861, 49861, 49845, 49843, 49861, 49870, 49969, 49974, 50039, 50048, 50084,
    50102, 50109],
  [0, 0, 0, 0, 32379, 32380, 34071, 34071, 35762, 35763, 37452, 37453, 39139, 39140,
    40824, 40826, 43952, 43953, 46374, 46375, 48960, 48962, 51689, 51690, 54543, 54545, 57566, 57567,
    60718, 60719, 64094, 64095, 67656, 67658, 39022, 39023, 41254, 41255, 43700, 43701, 46579, 46580,
    47726, 47728, 48942, 48944, 48791, 48793, 49429, 49430, 49998, 49999, 50550, 50551, 50928, 50929,
    51184, 51184, 51348, 51349, 51321, 51322, 51137, 51138, 50793, 50794, 50286, 50287, 49567, 49568,
    48408, 48410, 48966, 48968, 49430, 49433, 49780, 49784, 49968, 49973, 50085, 50090, 50094, 50095,
    50164, 50161, 50200, 50198, 50211, 50208, 50189, 50186, 50147, 50144, 50097, 50098, 50041, 50042,
    49983, 49984, 49930, 49930, 49887, 49887, 49863, 49874, 49886, 49892, 49975, 49984, 50035, 50048,
    50071, 50095],
  [0, 0, 0, 30355, 30356, 31941, 31942, 33527, 33528, 35111, 35112, 36693, 36694, 38273,
    38274, 41205, 41206, 43476, 43477, 45900, 45901, 48458, 48460, 51134, 51136, 53968, 53969, 56923,
    56924, 60088, 60089, 63427, 63429, 66938, 66940, 40261, 40262, 42554, 42555, 45252, 45253, 46325,
    46326, 47463, 47465, 48674, 48675, 48610, 48612, 49297, 49299, 49948, 49950, 50421, 50422, 50818,
    50819, 51094, 51095, 51278, 51279, 51281, 51282, 51129, 51130, 50821, 50822, 50348, 50349, 49666,
    49668, 48563, 48565, 49061, 49063, 49460, 49463, 49714, 49718, 49912, 49917, 50039, 50040, 50059,
    50057, 50136, 50134, 50182, 50179, 50192, 50189, 50180, 50178, 50154, 50155, 50116, 50117, 50064,
    50065, 50006, 50007, 49950, 49950, 49902, 49912, 49886, 49893, 49897, 49906, 49975, 49987, 50025,
    50045, 50051],
  [0, 0, 28570, 28570, 30062, 30063, 31555, 31555, 33046, 33047, 34534, 34535, 36022, 36023,
    38781, 38782, 40918, 40919, 43200, 43201, 45608, 45609, 48126, 48128, 50793, 50795, 53575, 53576,
    56553, 56555, 59696, 59698, 63001, 63002, 66462, 66464, 41544, 41545, 44083, 44084, 45091, 45092,
    46160, 46162, 47298, 47299, 48510, 48512, 48535, 48536, 49292, 49294, 49863, 49863, 50347, 50348,
    50755, 50756, 51043, 51044, 51243, 51244, 51265, 51266, 51136, 51137, 50848, 50849, 50395, 50397,
    49738, 49740, 48676, 48678, 49110, 49114, 49416, 49420, 49676, 49681, 49879, 49880, 50009, 50007,
    50039, 50037, 50122, 50120, 50165, 50163, 50183, 50181, 50185, 50186, 50169, 50170, 50133, 50134,
    50081, 50082, 50021, 50021, 49960, 49970, 49921, 49929, 49897, 49906, 49901, 49914, 49970, 49988,
    50009, 50030],
  [0, 26982, 26983, 28392, 28393, 29802, 29802, 31210, 31211, 32616, 32617, 34020, 34021, 36627,
    36628, 38645, 38646, 40800, 40801, 43074, 43075, 45453, 45454, 47972, 47973, 50598, 50600, 53411,
    53413, 56380, 56381, 59501, 59502, 62770, 62771, 66218, 66220, 43043, 43045, 43995, 43997, 45004,
    45005, 46076, 46078, 47220, 47221, 48445, 48446, 48572, 48573, 49248, 49249, 49824, 49825, 50314,
    50315, 50726, 50727, 51023, 51024, 51230, 51231, 51264, 51264, 51143, 51145, 50865, 50867, 50423,
    50425, 49779, 49782, 48744, 48747, 49088, 49093, 49397, 49401, 49658, 49659, 49860, 49858, 49993,
    49991, 50031, 50029, 50110, 50108, 50159, 50157, 50187, 50189, 50197, 50198, 50182, 50183, 50145,
    50146, 50090, 50091, 50026, 50037, 49975, 49982, 49929, 49939, 49901, 49914, 49900, 49918, 49958,
    49977, 50000]
]

private def width (r : ℕ) : ℕ := 12 + 2 * r
private def offset (r : ℕ) : ℕ := 13 - r
private def coeff (r : ℕ) : ℕ := [15, 8, 11, 14, 17, 21, 23, 30, 34, 38, 42, 47, 59].getD r 0
private def weight (r j : ℕ) : ℕ := if j < 114 then (rows.getD r []).getD j 0 else 50000

private lemma center (r : Fin 13) (h : ℕ) : 2 * (offset r * h) + width r * h = 38 * h := by
  have hr := r.isLt
  have he : 2 * offset r + width r = 38 := by unfold offset width; omega
  linear_combination congrArg (· * h) he

-- The recursion computes the certificate in the kernel. The rest of the proof uses Finset sums.
private def nsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nsum f n + f n

private lemma nsum_eq (f : ℕ → ℕ) (n : ℕ) : nsum f n = ∑ j ∈ range n, f j := by
  induction n <;> simp [nsum, sum_range_succ, *]

private lemma mass : ∑ r : Fin 13, coeff r * width r = 10012 := by decide
private lemma mass' : ∑ r : Fin 13, coeff r = 359 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma coverCertificate : ∀ q : Fin 114,
    10012 * 50000 ≤ nsum (fun r => coeff r * nsum (fun j => weight r (q + offset r + j)) (width r)) 13 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma normCertificate :
    nsum (fun r => coeff r * width r * nsum (fun j => weight r j ^ 2) 114) 13 = 2688450544349644 := by
  decide +kernel

noncomputable section

private def lam (r : Fin 13) : ℝ := (coeff r : ℝ) * width r / 10012
private def w (r : Fin 13) (j : ℕ) : ℝ := (weight r j : ℝ) / 50000
private def a : ℝ := 38 * 359 / 10012
private def b : ℝ := 1 + 2 * (2688450544349644 / (38 * 10012 * 50000 ^ 2) - 3)

private lemma lam_nonneg (r : Fin 13) : 0 ≤ lam r := by unfold lam; positivity
private lemma lam_sum : ∑ r : Fin 13, lam r = 1 := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) mass
  push_cast at h
  norm_num only [lam, ← sum_div, h, div_self (by norm_num : (10012 : ℝ) ≠ 0)]

private lemma w_one (r : Fin 13) {j : ℕ} (hj : 114 ≤ j) : w r j = 1 := by
  norm_num [w, weight, show ¬ j < 114 by omega]

private lemma cover (q : ℕ) :
    1 ≤ ∑ r : Fin 13, (coeff r : ℝ) / 10012 * ∑ j ∈ range (width r), w r (q + offset r + j) := by
  by_cases hq : q < 114
  · have hc := coverCertificate ⟨q, hq⟩
    simp_rw [nsum_eq, ← Fin.sum_univ_eq_sum_range] at hc
    have hc := Nat.cast_le (α := ℝ).mpr hc
    push_cast at hc
    simp_rw [w, ← sum_div, div_mul_div_comm, ← sum_div]
    exact (le_div_iff₀ (by norm_num)).2 (by norm_num at hc ⊢; exact hc)
  · have hw (r : Fin 13) (j : ℕ) : w r (q + offset r + j) = 1 := w_one _ (by omega)
    simpa [hw, div_mul_eq_mul_div, lam] using (le_of_eq lam_sum.symm)

private lemma boundaryNorm : ∑ r : Fin 13, lam r * ∑ j ∈ range 114, (w r j) ^ 2 =
    2688450544349644 / (10012 * 50000 ^ 2) := by
  have hn := normCertificate
  rw [nsum_eq, ← Fin.sum_univ_eq_sum_range] at hn
  simp_rw [nsum_eq] at hn
  have hn := congrArg (fun t : ℕ => (t : ℝ)) hn
  push_cast at hn
  unfold lam w
  simp_rw [div_pow, ← sum_div, div_mul_div_comm]
  rw [← sum_div, hn]

private lemma sum_blocks {R : Type*} [AddCommMonoid R] (m h : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (m * h), f i = ∑ j ∈ range m, ∑ t ∈ range h, f (j * h + t) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

-- Squaring a fiber size counts ordered pairs in the same fiber.
private lemma sum_fiber_sq {α : Type*} (P : Finset α) (T : Finset ℕ) (f : α → ℕ)
    (hf : ∀ u ∈ P, f u ∈ T) :
    ∑ n ∈ T, (P.filter fun u => f u = n).card ^ 2 =
      ((P ×ˢ P).filter fun p => f p.1 = f p.2).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1)
    (fun p hp => hf _ (mem_product.mp (mem_filter.mp hp).1).1)]
  refine sum_congr rfl fun n _ => ?_
  rw [sq, ← card_product, ← filter_product]
  congr 1
  ext p
  simp only [mem_filter, mem_product]
  aesop

private lemma collision_bound (A : Finset ℕ) (L o : ℕ) (hs : IsSidon (A : Set ℕ)) :
    (((A ×ˢ range L) ×ˢ (A ×ˢ range L)).filter
      fun p => p.1.1 + o + p.1.2 = p.2.1 + o + p.2.2).card ≤ A.card * L + L ^ 2 := by
  classical
  rw [← show ((A ×ˢ range L).disjSum (range L ×ˢ range L)).card = A.card * L + L ^ 2 by simp [sq]]
  refine card_le_card_of_injOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    if p.1.1 = p.2.1 then Sum.inl p.1 else Sum.inr (p.1.2, p.2.2)) ?_ ?_
  · rintro ⟨⟨x,i⟩,⟨y,j⟩⟩ hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    dsimp only
    split_ifs <;> simp [hp.1.1, hp.1.2]
  · rintro ⟨⟨x,i⟩,⟨y,j⟩⟩ hp ⟨⟨x',i'⟩,⟨y',j'⟩⟩ hp' he
    simp only [mem_coe, mem_filter, mem_product] at hp hp'
    dsimp only at he
    split_ifs at he with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
      congr <;> omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
      rcases hs x hp.1.1.1 x' hp'.1.1.1 y' hp'.1.2.1 y hp.1.2.1 (by omega) with ⟨rfl,rfl⟩ | ⟨he,_⟩
      · rfl
      · exact (h he).elim

private def u (A : Finset ℕ) (L o n : ℕ) : ℝ :=
  (((A ×ˢ range L).filter fun p => p.1 + o + p.2 = n).card : ℝ) / L

private lemma energy (A : Finset ℕ) {L o M : ℕ} (hs : IsSidon (A : Set ℕ)) (hL : 0 < L)
    (hf : ∀ x ∈ A, x + o + L ≤ M) :
    ∑ n ∈ range M, (u A L o n) ^ 2 ≤ 1 + (A.card : ℝ) / L := by
  have hc := (sum_fiber_sq (A ×ˢ range L) (range M) (fun p => p.1 + o + p.2) (by
    rintro ⟨x,i⟩ hi
    simp only [mem_product, mem_range] at hi ⊢
    have := hf x hi.1
    omega)).le.trans (collision_bound A L o hs)
  have hc := Nat.cast_le (α := ℝ).mpr hc
  push_cast at hc
  simp_rw [u, div_pow, ← sum_div]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ (sq_pos_of_pos hL')).2
  convert hc using 1
  field_simp
  ring

private lemma weightedEnergy (A : Finset ℕ) {N h : ℕ} (hh : 0 < h)
    (hA : ∀ x ∈ A, x ≤ N) (hs : IsSidon (A : Set ℕ)) :
    ∑ r : Fin 13, lam r * ∑ n ∈ range (N + 38 * h), (u A (width r * h) (offset r * h) n) ^ 2
      ≤ 1 + a * A.card / (38 * (h : ℝ)) := by
  have hl (r : Fin 13) : 0 < width r := by unfold width; omega
  have he (r : Fin 13) := energy A hs (Nat.mul_pos (hl r) hh) (o := offset r * h)
    (M := N + 38 * h) (fun x hx => by have := center r h; have := hA x hx; omega)
  refine (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (he r) (lam_nonneg r)).trans_eq ?_
  have hc := congrArg (fun t : ℕ => (t : ℝ)) mass'
  push_cast at hc
  simp_rw [mul_add, mul_one, sum_add_distrib, lam_sum, Nat.cast_mul]
  have ht (r : Fin 13) : lam r * ((A.card : ℝ) / (width r * (h : ℝ))) =
      (coeff r : ℝ) * (A.card / (10012 * (h : ℝ))) := by
    have hw : (width r : ℝ) ≠ 0 := by exact_mod_cast (hl r).ne'
    unfold lam
    field_simp
  simp_rw [ht, ← sum_mul, hc]
  unfold a
  ring

-- The boundary weights see only the distance to the closer endpoint.
private def Q (h M : ℕ) (r : Fin 13) (n : ℕ) : ℝ := w r (min n (M - 1 - n) / h)

private lemma Q_reflect (h : ℕ) (r : Fin 13) {M n : ℕ} (hn : n < M) :
    Q h M r (M - 1 - n) = Q h M r n := by
  unfold Q
  rw [show M - 1 - (M - 1 - n) = n by omega, min_comm]

private lemma Q_left {h M n : ℕ} (r : Fin 13) (hh : 0 < h) (hm : 114 * h ≤ M - 1 - n) :
    Q h M r n = w r (n / h) := by
  by_cases hn : n ≤ M - 1 - n
  · simp [Q, min_eq_left hn]
  · rw [Q, min_eq_right (by omega), w_one r ((Nat.le_div_iff_mul_le hh).2 hm),
      w_one r ((Nat.le_div_iff_mul_le hh).2 (by omega))]

private lemma cover_left {h N : ℕ} (hh : 0 < h) (hN : 228 * h ≤ N) (x : ℕ) (hx : 2 * x ≤ N) :
    1 ≤ ∑ r : Fin 13, lam r * ((∑ i ∈ range (width r * h),
      Q h (N + 38 * h) r (x + offset r * h + i)) / (width r * h : ℕ)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ht (r : Fin 13) : lam r * ((∑ i ∈ range (width r * h),
      Q h (N + 38 * h) r (x + offset r * h + i)) / (width r * h : ℕ)) =
        ∑ t ∈ range h, ((coeff r : ℝ) / 10012 *
          ∑ j ∈ range (width r), w r ((x + t) / h + offset r + j)) / h := by
    have hsum : ∑ i ∈ range (width r * h), Q h (N + 38 * h) r (x + offset r * h + i) =
        ∑ i ∈ range (width r * h), w r ((x + offset r * h + i) / h) := by
      refine sum_congr rfl fun i hi => Q_left r hh ?_
      have := center r h
      simp only [mem_range] at hi
      omega
    have hd (j t : ℕ) : (x + offset r * h + (j * h + t)) / h = (x + t) / h + offset r + j := by
      rw [show x + offset r * h + (j * h + t) = x + t + (offset r + j) * h by ring,
        Nat.add_mul_div_right _ _ hh, add_assoc]
    rw [hsum, sum_blocks, sum_comm]
    simp only [hd, Nat.cast_mul, ← sum_div, ← mul_sum]
    have hw : (width r : ℝ) ≠ 0 := by unfold width; positivity
    unfold lam
    field_simp
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [← sum_div]
  rw [le_div_iff₀ hh', one_mul]
  simpa using (sum_le_sum fun t (_ : t ∈ range h) => cover ((x + t) / h))

private lemma covering {h N : ℕ} (hh : 0 < h) (hN : 228 * h ≤ N) {x : ℕ} (hx : x ≤ N) :
    1 ≤ ∑ r : Fin 13, lam r * ((∑ i ∈ range (width r * h),
      Q h (N + 38 * h) r (x + offset r * h + i)) / (width r * h : ℕ)) := by
  by_cases hx' : 2 * x ≤ N
  · exact cover_left hh hN x hx'
  · have he (r : Fin 13) : ∑ i ∈ range (width r * h), Q h (N + 38 * h) r (x + offset r * h + i) =
        ∑ i ∈ range (width r * h), Q h (N + 38 * h) r (N - x + offset r * h + i) := by
      rw [← sum_range_reflect (fun i => Q h (N + 38 * h) r (x + offset r * h + i))]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      have := center r h
      rw [← Q_reflect h r (show x + offset r * h + (width r * h - 1 - i) < N + 38 * h by omega)]
      congr 1
      omega
    simp_rw [he]
    exact cover_left hh hN (N - x) (by omega)

private lemma Q_norm {h N : ℕ} (hh : 0 < h) (hN : 228 * h ≤ N) (r : Fin 13) :
    ∑ n ∈ range (N + 38 * h), (Q h (N + 38 * h) r n) ^ 2 =
      (N : ℝ) - 190 * (h : ℝ) + 2 * (h : ℝ) * ∑ j ∈ range 114, (w r j) ^ 2 := by
  set M := N + 38 * h
  set B := 114 * h
  set C := M - 2 * B
  have he : B + C + B = M := by omega
  have hl : ∑ i ∈ range B, (Q h M r i) ^ 2 = (h : ℝ) * ∑ j ∈ range 114, (w r j) ^ 2 := by
    have hf (i : ℕ) (hi : i ∈ range B) : (Q h M r i) ^ 2 = (w r (i / h)) ^ 2 := by
      simp only [mem_range] at hi
      rw [Q_left r hh (by omega)]
    rw [sum_congr rfl hf, sum_blocks, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = ∑ _ ∈ range h, (w r j) ^ 2 := by
        refine sum_congr rfl fun t ht => ?_
        rw [Nat.mul_comm j h, Nat.mul_add_div hh, Nat.div_eq_of_lt (mem_range.mp ht), add_zero]
      _ = _ := by simp
  have hm : ∑ i ∈ range C, (Q h M r (B + i)) ^ 2 = (C : ℝ) := by
    have hf (i : ℕ) (hi : i ∈ range C) : (Q h M r (B + i)) ^ 2 = 1 := by
      simp only [mem_range] at hi
      rw [Q, w_one r ((Nat.le_div_iff_mul_le hh).2 (le_min (by omega) (by omega))), one_pow]
    simp [sum_congr rfl hf]
  have hr : ∑ i ∈ range B, (Q h M r (B + C + i)) ^ 2 = ∑ i ∈ range B, (Q h M r i) ^ 2 := by
    rw [← sum_range_reflect (fun i => (Q h M r (B + C + i)) ^ 2)]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [show B + C + (B - 1 - i) = M - 1 - i by omega, Q_reflect h r (by omega)]
  rw [show range M = range (B + C + B) by rw [he], sum_range_add, sum_range_add, hm, hr, hl]
  have hC : C = N - 190 * h := by omega
  rw [hC, Nat.cast_sub (by omega), Nat.cast_mul]
  push_cast
  ring

private lemma weightedNorm {h N : ℕ} (hh : 0 < h) (hN : 228 * h ≤ N) :
    ∑ r : Fin 13, lam r * ∑ n ∈ range (N + 38 * h), (Q h (N + 38 * h) r n) ^ 2 =
      (N : ℝ) + b * (38 * (h : ℝ)) := by
  simp_rw [Q_norm hh hN, mul_add, mul_left_comm (lam _) (2 * (h : ℝ))]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, lam_sum, one_mul, boundaryNorm]
  unfold b
  ring

private lemma fiberAverage (A : Finset ℕ) {L o M : ℕ} (hf : ∀ x ∈ A, x + o + L ≤ M)
    (f : ℕ → ℝ) : ∑ n ∈ range M, f n * u A L o n =
      ∑ x ∈ A, (∑ i ∈ range L, f (x + o + i)) / (L : ℝ) := by
  have h := sum_fiberwise_of_maps_to' (s := A ×ˢ range L) (t := range M)
    (g := fun p => p.1 + o + p.2) (by
      rintro ⟨x,i⟩ hi
      simp only [mem_product, mem_range] at hi ⊢
      have := hf x hi.1
      omega) f
  simp only [sum_const, nsmul_eq_mul, sum_product] at h
  simp_rw [u, ← mul_div_assoc, mul_comm (f _), ← sum_div]
  rw [h]

private lemma quadratic (A : Finset ℕ) {h N : ℕ} (hh : 0 < h) (hN : 228 * h ≤ N)
    (hA : ∀ x ∈ A, x ≤ N) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ^ 2 ≤ ((N : ℝ) + b * (38 * (h : ℝ))) * (1 + a * A.card / (38 * (h : ℝ))) := by
  let M := N + 38 * h
  let f (r : Fin 13) := Q h M r
  let g (r : Fin 13) := u A (width r * h) (offset r * h)
  have hf (r : Fin 13) : ∀ x ∈ A, x + offset r * h + width r * h ≤ M := by
    intro x hx
    have := center r h
    have := hA x hx
    dsimp [M]
    omega
  have hcov : (A.card : ℝ) ≤ ∑ r : Fin 13, lam r * ∑ n ∈ range M, f r n * g r n := by
    simp_rw [f, g, fiberAverage A (hf _), mul_sum]
    rw [sum_comm]
    simpa using (sum_le_sum fun x (hx : x ∈ A) => covering hh hN (hA x hx))
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ ×ˢ range M)
    (r := fun p : Fin 13 × ℕ => lam p.1 * (f p.1 p.2 * g p.1 p.2))
    (f := fun p => lam p.1 * (f p.1 p.2) ^ 2) (g := fun p => lam p.1 * (g p.1 p.2) ^ 2)
    (fun p _ => mul_nonneg (lam_nonneg p.1) (sq_nonneg _))
    (fun p _ => mul_nonneg (lam_nonneg p.1) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))
  simp only [sum_product, ← mul_sum] at hcs
  rw [show ∑ r : Fin 13, lam r * ∑ n ∈ range M, (f r n) ^ 2 = _ from weightedNorm hh hN] at hcs
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcov 2).trans (hcs.trans ?_)
  exact mul_le_mul_of_nonneg_left (weightedEnergy A hh hA hs) (by unfold b; positivity)

-- Bound the linear coefficient after choosing the scale H near 1.444 t³.
private lemma close (t H k : ℝ) (ht : (10 ^ 6 : ℝ) ≤ t) (hH : 0 < H) (hk : 0 ≤ k)
    (hl : 144399 / 100000 * t ^ 3 ≤ H) (hu : H ≤ 361 / 250 * t ^ 3)
    (hquad : k ^ 2 ≤ (t ^ 4 + b * H) * (1 + a * k / H)) :
    k ≤ t ^ 2 + 9434 / 10000 * t := by
  have ht0 : 0 < t := by linarith
  have ht3 : 0 < t ^ 3 := by positivity
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h1 : t ^ 4 + b * H ≤ t ^ 4 + 94310 / 100000 * t ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu hb, mul_le_mul_of_nonneg_right
      (show b * (361 / 250) ≤ 94310 / 100000 by norm_num [b]) ht3.le]
  have h2 : 1 + a * k / H ≤ 1 + 94362 / 100000 * k / t ^ 3 := by
    rw [add_le_add_iff_left, div_le_div_iff₀ hH ht3]
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (94362 / 100000 : ℝ) * k by positivity),
      mul_le_mul_of_nonneg_right (show a ≤ 94362 / 100000 * (144399 / 100000) by norm_num [a])
        (mul_nonneg hk ht3.le)]
  have h : k ^ 2 ≤ t ^ 4 + 94310 / 100000 * t ^ 3 + 94362 / 100000 * (t + 94310 / 100000) * k :=
    (hquad.trans (mul_le_mul h1 h2 (by positivity) (by positivity))).trans_eq (by field_simp)
  set M := t ^ 2 + 9434 / 10000 * t
  by_contra! hlt
  have hs : 0 < k + M - 94362 / 100000 * (t + 94310 / 100000) := by
    dsimp [M] at hlt ⊢
    nlinarith only [ht, hlt, sq_nonneg t]
  have hm : t ^ 4 + 94310 / 100000 * t ^ 3 + 94362 / 100000 * (t + 94310 / 100000) * M < M ^ 2 := by
    dsimp [M]
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht), sq_pos_of_pos ht0,
      mul_nonneg ht0.le (show 0 ≤ t - 1 by linarith)]
  nlinarith only [h, hm, mul_pos (sub_pos.mpr hlt) hs]

private lemma card_bound {N : ℕ} (hN : 10 ^ 24 ≤ N) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x ≤ N) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + 9434 / 10000 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  set t := (N : ℝ) ^ (4⁻¹ : ℝ)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht4 : t ^ 4 = (N : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have ht : (10 ^ 6 : ℝ) ≤ t := le_of_pow_le_pow_left₀ (n := 4) (by decide) ht0 (by
    rw [ht4]
    have hn := Nat.cast_le (α := ℝ).mpr hN
    norm_num at hn ⊢
    exact hn)
  have ht2 : t ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have ht3 : (10 ^ 18 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (show 0 ≤ (10 ^ 6 : ℝ) by positivity) ht 3
    norm_num at this ⊢
    exact this
  let h := ⌊(19 / 500 : ℝ) * t ^ 3⌋₊
  have hh : 0 < h := Nat.floor_pos.mpr (by linarith only [ht3])
  have hfloor : (h : ℝ) ≤ 19 / 500 * t ^ 3 := Nat.floor_le (by linarith only [ht3])
  have hnext : 19 / 500 * t ^ 3 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 144399 / 100000 * t ^ 3 ≤ 38 * (h : ℝ) := by linarith only [hnext, ht3]
  have hhi : 38 * (h : ℝ) ≤ 361 / 250 * t ^ 3 := by linarith only [hfloor]
  have hlarge : 228 * h ≤ N := by
    have h' : 228 * (h : ℝ) ≤ N := by
      nlinarith only [hhi, ht4, mul_nonneg (show 0 ≤ t - 9 by linarith) (by linarith : 0 ≤ t ^ 3)]
    exact_mod_cast h'
  have hq := quadratic A hh hlarge hA hs
  rw [← ht4] at hq
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [← ht2]
  exact close t _ _ ht (by positivity) (Nat.cast_nonneg _) hlo hhi hq

private lemma eventually_F_le : ∀ᶠ N in atTop,
    Green31.F N ≤ Real.sqrt (N : ℝ) + 9434 / 10000 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine eventually_atTop.mpr ⟨10 ^ 24, fun N hN => ?_⟩
  unfold Green31.F Finset.maxSidonSubsetCard
  set B := Real.sqrt (N : ℝ) + 9434 / 10000 * (N : ℝ) ^ (4⁻¹ : ℝ)
  have hB : 0 ≤ B := by positivity
  refine le_trans (Nat.cast_le.mpr ?_) (Nat.floor_le hB)
  refine Finset.sup_le fun A hA => ?_
  have hA := mem_filter.mp hA
  exact Nat.le_floor (card_bound hN A (fun x hx => (mem_Icc.mp (mem_powerset.mp hA.1 hx)).2) hA.2)

end
end OMA.Green31Upper

noncomputable def OMA.answer (N : ℕ) : ℝ :=
  Real.sqrt (N : ℝ) + (9434 / 10000 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ)

theorem OMA.solution :
    Green31.green_31.variants.upper_eventually.answer = OMA.answer →
      type_of% @Green31.green_31.variants.upper_eventually := by
  intro h
  rw [h]
  exact ⟨OMA.Green31Upper.eventually_F_le, 9434 / 10000, by norm_num, 0,
    Filter.Eventually.of_forall fun N => by simp [OMA.answer]⟩
