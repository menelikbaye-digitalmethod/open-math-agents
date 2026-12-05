import OMAStatements.S_mo_504268
import Mathlib

open PowerSeries Finset

namespace OMA.P504268

def bt : List ℚ := [
  (1 : ℚ),
  ((1 : ℚ) / 2),
  ((1 : ℚ) / 6),
  (0 : ℚ),
  ((-1 : ℚ) / 30),
  (0 : ℚ),
  ((1 : ℚ) / 42),
  (0 : ℚ),
  ((-1 : ℚ) / 30),
  (0 : ℚ),
  ((5 : ℚ) / 66),
  (0 : ℚ),
  ((-691 : ℚ) / 2730),
  (0 : ℚ),
  ((7 : ℚ) / 6),
  (0 : ℚ),
  ((-3617 : ℚ) / 510),
  (0 : ℚ),
  ((43867 : ℚ) / 798),
  (0 : ℚ),
  ((-174611 : ℚ) / 330),
  (0 : ℚ),
  ((854513 : ℚ) / 138),
  (0 : ℚ),
  ((-236364091 : ℚ) / 2730),
  (0 : ℚ),
  ((8553103 : ℚ) / 6),
  (0 : ℚ),
  ((-23749461029 : ℚ) / 870),
  (0 : ℚ),
  ((8615841276005 : ℚ) / 14322),
  (0 : ℚ),
  ((-7709321041217 : ℚ) / 510),
  (0 : ℚ),
  ((2577687858367 : ℚ) / 6),
  (0 : ℚ),
  ((-26315271553053477373 : ℚ) / 1919190),
  (0 : ℚ),
  ((2929993913841559 : ℚ) / 6),
  (0 : ℚ),
  ((-261082718496449122051 : ℚ) / 13530),
  (0 : ℚ),
  ((1520097643918070802691 : ℚ) / 1806),
  (0 : ℚ),
  ((-27833269579301024235023 : ℚ) / 690),
  (0 : ℚ),
  ((596451111593912163277961 : ℚ) / 282),
  (0 : ℚ),
  ((-5609403368997817686249127547 : ℚ) / 46410),
  (0 : ℚ),
  ((495057205241079648212477525 : ℚ) / 66),
  (0 : ℚ),
  ((-801165718135489957347924991853 : ℚ) / 1590),
  (0 : ℚ),
  ((29149963634884862421418123812691 : ℚ) / 798),
  (0 : ℚ),
  ((-2479392929313226753685415739663229 : ℚ) / 870),
  (0 : ℚ),
  ((84483613348880041862046775994036021 : ℚ) / 354),
  (0 : ℚ),
  ((-1215233140483755572040304994079820246041491 : ℚ) / 56786730),
  (0 : ℚ),
  ((12300585434086858541953039857403386151 : ℚ) / 6),
  (0 : ℚ),
  ((-106783830147866529886385444979142647942017 : ℚ) / 510),
  (0 : ℚ),
  ((1472600022126335654051619428551932342241899101 : ℚ) / 64722),
  (0 : ℚ),
  ((-78773130858718728141909149208474606244347001 : ℚ) / 30),
  (0 : ℚ),
  ((1505381347333367003803076567377857208511438160235 : ℚ) / 4686),
  (0 : ℚ),
  ((-5827954961669944110438277244641067365282488301844260429 : ℚ) / 140100870),
  (0 : ℚ),
  ((34152417289221168014330073731472635186688307783087 : ℚ) / 6),
  (0 : ℚ),
  ((-24655088825935372707687196040585199904365267828865801 : ℚ) / 30),
  (0 : ℚ),
  ((414846365575400828295179035549542073492199375372400483487 : ℚ) / 3318),
  (0 : ℚ),
  ((-4603784299479457646935574969019046849794257872751288919656867 : ℚ) / 230010),
  (0 : ℚ),
  ((1677014149185145836823154509786269900207736027570253414881613 : ℚ) / 498),
  (0 : ℚ),
  ((-2024576195935290360231131160111731009989917391198090877281083932477 : ℚ) / 3404310),
  (0 : ℚ),
  ((660714619417678653573847847426261496277830686653388931761996983 : ℚ) / 6),
  (0 : ℚ),
  ((-1311426488674017507995511424019311843345750275572028644296919890574047 : ℚ) / 61410),
  (0 : ℚ),
  ((1179057279021082799884123351249215083775254949669647116231545215727922535 : ℚ) / 272118),
  (0 : ℚ),
  ((-1295585948207537527989427828538576749659341483719435143023316326829946247 : ℚ) / 1410),
  (0 : ℚ),
  ((1220813806579744469607301679413201203958508415202696621436215105284649447 : ℚ) / 6),
  (0 : ℚ),
  ((-211600449597266513097597728109824233673043954389060234150638733420050668349987259 : ℚ) / 4501770),
  (0 : ℚ),
  ((67908260672905495624051117546403605607342195728504487509073961249992947058239 : ℚ) / 6)]

theorem tbl_ok : ∀ i < 99, bt.getD i 0 =
    1 - ∑ k ∈ range i, ((i.descFactorial k / k.factorial : ℕ) : ℚ) / ((i : ℚ) - k + 1) * bt.getD k 0 := by
  decide +kernel

theorem bern'_eq : ∀ i, i < 99 → bernoulli' i = bt.getD i 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [bernoulli'_def, tbl_ok i hi]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [ih k hk' (by omega), Nat.choose_eq_descFactorial_div_factorial]

def bb (i : ℕ) : ℚ := (-1) ^ i * bt.getD i 0

theorem bern_eq (i : ℕ) (hi : i < 99) : bernoulli i = bb i := by
  rw [bernoulli, bern'_eq i hi, bb]

def cP (m j : ℕ) : ℚ :=
  ∑ a ∈ range (j + 1), ((m.descFactorial a / a.factorial : ℕ) : ℚ) *
    (((m.descFactorial (j - a) / (j - a).factorial : ℕ) : ℚ) * 2 ^ (j - a))

def ell (m : ℕ) : ℚ := if m = 0 then 0 else (-1 : ℚ) ^ (m + 1) / m * (1 + 2 ^ m)

theorem coeff_one_add_X_pow (m a : ℕ) : coeff a ((1 + X : ℚ⟦X⟧) ^ m) = (m.choose a : ℚ) := by
  have h : (1 + X : ℚ⟦X⟧) ^ m = (((1 : Polynomial ℚ) + Polynomial.X) ^ m).toPowerSeries := by
    simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem coeff_fB_pow (m j : ℕ) : coeff j (OMA.S_mo_504268.fB ^ m) = cP m j := by
  have h2 : (1 + 2 * X : ℚ⟦X⟧) = rescale (2 : ℚ) (1 + X) := by
    rw [map_add, map_one, rescale_X, map_ofNat]
  rw [OMA.S_mo_504268.fB, h2, mul_pow, ← map_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cP]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [coeff_rescale, coeff_one_add_X_pow, coeff_one_add_X_pow,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  ring

theorem coeff_logfB (m : ℕ) : coeff m OMA.S_mo_504268.logfB = ell m := by
  rw [OMA.S_mo_504268.logfB, map_add, coeff_rescale, coeff_log, ell]
  split_ifs with h
  · simp
  · simp only [Algebra.algebraMap_self_apply]
    ring

theorem final : ∀ n ∈ Icc 1 12,
    -bb (8 * n + 2) / (3 * ((8 * n + 2 : ℕ) : ℚ)) * (1 + 1 / (2 : ℚ) ^ (1 + 4 * n)) *
        (∑ j ∈ range (1 + 6 * n + 1), cP (2 * n) j * ell (1 + 6 * n - j)) =
      ∑ k ∈ range (4 * n + 1), cP (2 * n) k *
        (bb (1 + k + 2 * n) / ((1 + k + 2 * n : ℕ) : ℚ)) *
        (bb (6 * n - k + 1) / ((6 * n - k + 1 : ℕ) : ℚ)) := by
  decide +kernel

end OMA.P504268

open OMA.P504268 in
theorem OMA.solution : type_of% @OMA.S_mo_504268.main := by
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bern_eq (8 * n + 2) (by omega)]
  refine Eq.trans ?_ (Eq.trans (final n hn) ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [coeff_fB_pow, coeff_logfB]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [coeff_fB_pow, bern_eq (1 + k + 2 * n) (by omega), bern_eq (6 * n - k + 1) (by omega)]
