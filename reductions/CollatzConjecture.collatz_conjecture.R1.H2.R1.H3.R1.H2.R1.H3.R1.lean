import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @tugayabdulla

/-!
# Mod-`2 ^ 16` Terras sieve for R1.H2.R1.H3.R1.H2.R1.H3

The 64 surviving classes modulo `2 ^ 10` of the leaf lift to 4096 classes modulo `2 ^ 16`.
`main` eliminates 30 classes modulo `2 ^ 12`, 85 classes modulo `2 ^ 13`, 173 classes modulo `2 ^ 15`, 476 classes modulo `2 ^ 16` (1982 classes modulo `2 ^ 16`, leaving 2114) inside Lean:
for each certified class a kernel-checked certificate (`decide +kernel` over an explicit
`(residue, step count)` list) together with a short argument proves (via a self-contained copy of the Terras parity invariance and an exact affine identity
`2 ^ e * T^m n + 3 ^ o * r = 2 ^ e * T^m r + 3 ^ o * n`) that every `n >= 100000` in the class
descends strictly below `n` within 40 steps, which contradicts the leaf's non-descent hypotheses.

The surviving classes are split by `n % 1024` into the four hypotheses `H1`..`H4`, each the leaf
restricted to its group, with the certified classes excluded via `∉`-lists.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

open CollatzConjecture

/-- The leaf restricted to the `n % 1024` classes of group 1, certified classes excluded. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([27,47,155,231,239,251,415,463,539,559,679,703,751,767,859,1019] : List ℕ) →
    n % 4096 ∉ ([231,463,1019,1703,2203,2587,2907,3119] : List ℕ) →
    n % 8192 ∉ ([539,679,1071,1563,1727,2075,2095,2607,3067,4091,4251,4955,5275,5371,5871,5979,6375,6559,6607,7399,7631,7847] : List ℕ) →
    n % 32768 ∉ ([415,1275,1775,2279,2299,2727,2799,3303,3611,4655,7163,8187,8347,8431,9051,9371,9679,10075,10655,11679,11943,11967,12827,12967,13851,14895,15919,18895,19199,19919,20507,20527,22207,23231,23803,24303,25831,29743,30715,30747,30767,31771,31899,32603] : List ℕ) →
    n % 65536 ∉ ([559,767,859,1179,3487,3535,4335,4635,4775,4799,5583,5823,6703,7871,11727,11823,13339,14015,14363,14383,15103,15515,15599,16411,16431,16635,17135,17659,18159,19111,19135,19687,19707,20207,21039,21735,22555,22575,23707,24571,24731,24815,25851,26015,26063,26351,26367,26459,26619,27039,27303,27675,27879,28327,28351,28507,29087,29231,30235,30971,31471,32283,32303,32763,32923,33007,34255,34651,35231,35279,35583,36519,36543,36891,36911,38427,39615,40187,40351,40495,40687,42215,43471,43775,45083,45103,46127,47099,47807,48155,48379,48879,48987,49567,50407,51431,51451,51951,52763,54319,55291,55535,56315,56347,57179,57759,58203,58523,59623,59643,60143,60571,60831,60955,61979,62119,63023,64047,64167,64507] : List ℕ) →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- The leaf restricted to the `n % 1024` classes of group 2, certified classes excluded. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([167,207,223,283,303,487,543,603,719,763,799,871,879,895,959,1023] : List ℕ) →
    n % 4096 ∉ ([879,1231,1787,1823,2351,2591,3295,3559,3675] : List ℕ) →
    n % 8192 ∉ ([207,303,543,719,799,1191,1247,1327,1567,1983,2271,2331,3835,3967,4859,5607,5723,6631,6747,7023,7375,7967,8047] : List ℕ) →
    n % 32768 ∉ ([1903,2767,2847,4031,6907,8063,8795,9087,11119,11567,11807,12063,12143,12511,12571,13007,13087,14031,14271,15295,16123,16871,17147,18011,18639,19035,19623,20783,21023,21727,21807,22047,22751,22811,23399,23835,26087,27111,27855,28879,29863,30591,30887] : List ℕ) →
    n % 65536 ∉ ([603,1627,2927,3239,4319,4379,4815,4895,4991,5343,5423,5663,7015,7103,7451,7471,7711,7931,9819,9935,10727,11431,12495,12775,13535,13615,13855,14207,14503,14543,15207,15643,18919,19151,19231,20687,22399,22695,25471,25599,27343,27423,27951,28191,28447,28527,29631,30415,30575,30655,32703,33255,33531,33663,35023,35419,35579,36143,36383,36639,36719,37167,37407,37467,37735,38171,38607,38847,39135,39195,41183,41243,41447,41723,42471,43215,43611,43967,44239,45223,45359,45599,46247,47327,47387,48295,50663,51055,52071,52431,52507,53183,54439,56059,56191,57215,57947,59247,59263,59559,60271,61135,61375,61663,61723,62159,62239,63335,64207,64251,64287,64447,65275,65407] : List ℕ) →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- The leaf restricted to the `n % 1024` classes of group 3, certified classes excluded. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([91,127,319,359,383,447,495,511,615,667,743,795,831,927,935,1007] : List ℕ) →
    n % 4096 ∉ ([383,615,935,1855,2031,2975] : List ℕ) →
    n % 8192 ∉ ([2431,2663,3455,3687,3903,4079,4223,4455,4927,5023,5103,5439,5615,5787,6047,7079,7259,7911,8103] : List ℕ) →
    n % 32768 ∉ ([127,831,1151,2983,3163,4007,4187,5631,6503,6759,7487,7783,9711,9959,10735,13695,15343,16027,16287,16743,17727,17767,18751,20199,20927,21223,22655,22911,23359,23935,24559,25503,25583,25691,26267,26527,26535,27291,29467,30311,32239,32575] : List ℕ) →
    n % 65536 ∉ ([359,1519,1535,2367,2407,2495,2791,3815,5863,6639,6975,7551,7835,8095,8551,9119,9199,9599,10151,10559,10907,11035,11247,12007,12799,13671,13927,15167,15487,15743,15855,16191,16511,16831,17127,17311,17391,18343,18523,18559,19099,19367,19547,21595,22015,22119,22887,23143,24047,24383,24703,25371,26343,27119,27559,27739,28095,29823,30079,30207,31079,31335,31727,32859,33087,34111,34151,34535,35311,36159,36635,37311,37607,38271,39039,39295,39919,40943,41627,42075,42303,42343,42651,42911,44699,44959,45503,45799,45851,47231,47423,47487,49135,49983,50267,50303,50843,51103,52031,52735,53159,53339,54043,55207,55963,56639,56935,57839,58175,58495,58863,58983,60911,61351,61531,64831,64871,65127,65179,65439] : List ℕ) →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- The leaf restricted to the `n % 1024` classes of group 4, certified classes excluded. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([31,63,71,103,111,159,191,255,327,411,479,623,639,671,839,991] : List ℕ) →
    n % 4096 ∉ ([1087,1435,1647,2239,3143,3911,4063] : List ℕ) →
    n % 8192 ∉ ([191,255,623,1135,1215,2015,2079,3039,3135,3483,3551,4159,4199,4507,5191,5959,6215,6815,6983,7495,7791] : List ℕ) →
    n % 32768 ∉ ([411,839,1095,2119,2303,2719,3743,4287,5231,5311,5599,6175,6255,6783,7199,9375,10055,10863,11079,12543,13567,14399,14439,15839,16863,17735,20079,21103,21471,22939,23615,24639,24647,24679,25247,25703,27759,27839,27975,28703,28999,30687,31711,32155] : List ℕ) →
    n % 65536 ∉ ([479,1183,1351,2671,2687,2887,3103,3695,5087,5375,6207,6247,6555,7231,8263,8671,8863,9319,9543,11887,12319,12615,13279,13951,14303,14747,15423,15771,16455,17055,17223,17479,17511,20127,20511,20591,20807,21615,21695,22495,23167,23583,23663,23711,23743,23963,25415,25671,26439,27903,28319,28927,29807,29887,30975,31199,31359,31775,32223,34271,34631,34927,37119,37487,38047,39535,40039,40415,41023,41063,42239,43071,43111,43335,44143,44223,44359,45535,45679,46407,48095,49215,49255,49311,49563,50143,50847,51271,51455,51611,51871,52335,52415,52551,53319,53439,53887,53919,54303,54375,54751,55327,55407,56287,57375,57671,57755,58527,59463,59647,60015,60063,60231,61631,62279,62719,62943,63519,63551,63591,63599,65183] : List ℕ) →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

lemma sv_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [collatzStep, he]

lemma sv_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, ho]

lemma sv_div2 {a b d : ℕ} (h : a % (2 * d) = b % (2 * d)) :
    (a / 2) % d = (b / 2) % d := by
  have ha : a / 2 = d * (a / (2 * d)) + (a % (2 * d)) / 2 := by
    have h1 : a = 2 * d * (a / (2 * d)) + a % (2 * d) := (Nat.div_add_mod a (2 * d)).symm
    have h2 : 2 * d * (a / (2 * d)) = 2 * (d * (a / (2 * d))) := by ring
    omega
  have hb : b / 2 = d * (b / (2 * d)) + (b % (2 * d)) / 2 := by
    have h1 : b = 2 * d * (b / (2 * d)) + b % (2 * d) := (Nat.div_add_mod b (2 * d)).symm
    have h2 : 2 * d * (b / (2 * d)) = 2 * (d * (b / (2 * d))) := by ring
    omega
  rw [ha, hb, h, Nat.mul_add_mod, Nat.mul_add_mod]

lemma sv_mod2 {a b j : ℕ} (hj : 0 < j) (h : a % 2 ^ j = b % 2 ^ j) :
    a % 2 = b % 2 := by
  have hdvd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  rw [← Nat.mod_mod_of_dvd a hdvd, h, Nat.mod_mod_of_dvd b hdvd]

lemma sv_mul3 {a b d : ℕ} (h : a % d = b % d) :
    (3 * a + 1) % d = (3 * b + 1) % d := by
  rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

lemma sv_mono (r : ℕ) {i j : ℕ} (hij : i ≤ j) :
    ((Finset.range i).filter (fun s => collatzStep^[s] r % 2 = 0)).card ≤
    ((Finset.range j).filter (fun s => collatzStep^[s] r % 2 = 0)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))

lemma sv_terras (n r : ℕ) : ∀ m k : ℕ,
    n % 2 ^ k = r % 2 ^ k →
    (∀ i < m, ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card < k) →
    (collatzStep^[m] n) % 2 ^ (k - ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card) =
    (collatzStep^[m] r) % 2 ^ (k - ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card) ∧
    ∀ i < m, collatzStep^[i] n % 2 = collatzStep^[i] r % 2
  | 0, k, hmod, _ => by
    refine ⟨by simpa using hmod, ?_⟩
    intro i hi
    omega
  | m + 1, k, hmod, hlt => by
    obtain ⟨hih_mod, hih_par⟩ := sv_terras n r m k hmod (fun i hi => hlt i (by omega))
    have he_lt : ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card < k :=
      hlt m (by omega)
    have hpar_m : collatzStep^[m] n % 2 = collatzStep^[m] r % 2 :=
      sv_mod2 (by omega) hih_mod
    have hni : m ∉ (Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0) := by simp
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Finset.range_add_one, Finset.filter_insert]
      by_cases hr0 : collatzStep^[m] r % 2 = 0
      · have hn0 : collatzStep^[m] n % 2 = 0 := by omega
        rw [sv_even hn0, sv_even hr0]
        simp only [hr0, ↓reduceIte, Finset.card_insert_of_notMem hni]
        set em := ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card
        have hpow : 2 ^ (k - em) = 2 * 2 ^ (k - (em + 1)) := by
          have hexp : k - em = (k - (em + 1)) + 1 := by omega
          rw [hexp, pow_succ']
        rw [hpow] at hih_mod
        exact sv_div2 hih_mod
      · have hr1 : collatzStep^[m] r % 2 = 1 := by omega
        have hn1 : collatzStep^[m] n % 2 = 1 := by omega
        rw [sv_odd hn1, sv_odd hr1]
        simp only [hr0, ↓reduceIte]
        exact sv_mul3 hih_mod
    · intro i hi
      by_cases him : i < m
      · exact hih_par i him
      · have hieq : i = m := by omega
        rw [hieq]
        exact hpar_m

lemma sv_affine (n r : ℕ) : ∀ m : ℕ,
    (∀ i < m, collatzStep^[i] n % 2 = collatzStep^[i] r % 2) →
    2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m] n + 3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r =
    2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m] r + 3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * n
  | 0, _ => by simp [Nat.add_comm]
  | m + 1, hpar => by
    have ih := sv_affine n r m (fun i hi => hpar i (by omega))
    have hp := hpar m (by omega)
    have hni0 : m ∉ (Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0) := by simp
    have hni1 : m ∉ (Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 1) := by simp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.range_add_one,
      Finset.filter_insert, Finset.filter_insert]
    by_cases hr0 : collatzStep^[m] r % 2 = 0
    · have hn0 : collatzStep^[m] n % 2 = 0 := by omega
      have hr1 : ¬ (collatzStep^[m] r % 2 = 1) := by omega
      rw [sv_even hn0, sv_even hr0]
      rw [if_pos hr0, if_neg hr1, Finset.card_insert_of_notMem hni0]
      have ha : 2 * (collatzStep^[m] n / 2) = collatzStep^[m] n :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn0)
      have hb : 2 * (collatzStep^[m] r / 2) = collatzStep^[m] r :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr0)
      rw [pow_succ, mul_assoc, ha, mul_assoc, hb]
      exact ih
    · have hr1 : collatzStep^[m] r % 2 = 1 := by omega
      have hn1 : collatzStep^[m] n % 2 = 1 := by omega
      rw [sv_odd hn1, sv_odd hr1]
      rw [if_neg hr0, if_pos hr1, Finset.card_insert_of_notMem hni1]
      rw [pow_succ]
      nlinarith [ih]

lemma sv_lin (A B x y r N n : ℕ) (h : A * x + B * r = A * y + B * n)
    (hc : A * y + B * N < A * N + B * r) (hAB : B < A) (hn : N ≤ n) : x < n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : B * d ≤ A * d := Nat.mul_le_mul_right d hAB.le
  have h2 : A * x < A * (N + d) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left h2

lemma sv_descend (n K N0 : ℕ) (P : List (ℕ × ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < K ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * N0 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * N0 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1)
    (hn : n % 2 ^ K ∈ P.map Prod.fst) (hN : N0 ≤ n) :
    ∃ m : ℕ, m ≤ 40 ∧ collatzStep^[m] n < n := by
  obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hn
  obtain ⟨h1, h40, he, hr, hc⟩ := hP p hp
  have hmod : n % 2 ^ K = p.1 % 2 ^ K := by rw [hp1, Nat.mod_mod]
  have hlt : ∀ i < p.2, ((Finset.range i).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < K :=
    fun i hi => lt_of_le_of_lt (sv_mono p.1 (by omega : i ≤ p.2 - 1)) he
  have hpar := (sv_terras n p.1 p.2 K hmod hlt).2
  exact ⟨p.2, h40, sv_lin _ _ _ _ _ _ _ (sv_affine n p.1 p.2 hpar) hc hr hN⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert12_1 : ∀ p ∈ ([(231, 19), (463, 19), (1019, 19), (1703, 19), (2203, 19), (2587, 19), (2907, 19), (3119, 19)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 12 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map12_1 : ([(231, 19), (463, 19), (1019, 19), (1703, 19), (2203, 19), (2587, 19), (2907, 19), (3119, 19)] : List (ℕ × ℕ)).map Prod.fst =
    ([231, 463, 1019, 1703, 2203, 2587, 2907, 3119] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert13_1 : ∀ p ∈ ([(539, 21), (679, 21), (1071, 21), (1563, 21), (1727, 21), (2075, 21), (2095, 21), (2607, 21), (3067, 21), (4091, 21), (4251, 21), (4955, 21), (5275, 21), (5371, 21), (5871, 21), (5979, 21), (6375, 21), (6559, 21), (6607, 21), (7399, 21), (7631, 21), (7847, 21)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 13 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map13_1 : ([(539, 21), (679, 21), (1071, 21), (1563, 21), (1727, 21), (2075, 21), (2095, 21), (2607, 21), (3067, 21), (4091, 21), (4251, 21), (4955, 21), (5275, 21), (5371, 21), (5871, 21), (5979, 21), (6375, 21), (6559, 21), (6607, 21), (7399, 21), (7631, 21), (7847, 21)] : List (ℕ × ℕ)).map Prod.fst =
    ([539, 679, 1071, 1563, 1727, 2075, 2095, 2607, 3067, 4091, 4251, 4955, 5275, 5371, 5871, 5979, 6375, 6559, 6607, 7399, 7631, 7847] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert15_1 : ∀ p ∈ ([(415, 24), (1275, 24), (1775, 24), (2279, 24), (2299, 24), (2727, 24), (2799, 24), (3303, 24), (3611, 24), (4655, 24), (7163, 24), (8187, 24), (8347, 24), (8431, 24), (9051, 24), (9371, 24), (9679, 24), (10075, 24), (10655, 24), (11679, 24), (11943, 24), (11967, 24), (12827, 24), (12967, 24), (13851, 24), (14895, 24), (15919, 24), (18895, 24), (19199, 24), (19919, 24), (20507, 24), (20527, 24), (22207, 24), (23231, 24), (23803, 24), (24303, 24), (25831, 24), (29743, 24), (30715, 24), (30747, 24), (30767, 24), (31771, 24), (31899, 24), (32603, 24)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 15 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map15_1 : ([(415, 24), (1275, 24), (1775, 24), (2279, 24), (2299, 24), (2727, 24), (2799, 24), (3303, 24), (3611, 24), (4655, 24), (7163, 24), (8187, 24), (8347, 24), (8431, 24), (9051, 24), (9371, 24), (9679, 24), (10075, 24), (10655, 24), (11679, 24), (11943, 24), (11967, 24), (12827, 24), (12967, 24), (13851, 24), (14895, 24), (15919, 24), (18895, 24), (19199, 24), (19919, 24), (20507, 24), (20527, 24), (22207, 24), (23231, 24), (23803, 24), (24303, 24), (25831, 24), (29743, 24), (30715, 24), (30747, 24), (30767, 24), (31771, 24), (31899, 24), (32603, 24)] : List (ℕ × ℕ)).map Prod.fst =
    ([415, 1275, 1775, 2279, 2299, 2727, 2799, 3303, 3611, 4655, 7163, 8187, 8347, 8431, 9051, 9371, 9679, 10075, 10655, 11679, 11943, 11967, 12827, 12967, 13851, 14895, 15919, 18895, 19199, 19919, 20507, 20527, 22207, 23231, 23803, 24303, 25831, 29743, 30715, 30747, 30767, 31771, 31899, 32603] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert16_1 : ∀ p ∈ ([(559, 26), (767, 26), (859, 26), (1179, 26), (3487, 26), (3535, 26), (4335, 26), (4635, 26), (4775, 26), (4799, 26), (5583, 26), (5823, 26), (6703, 26), (7871, 26), (11727, 26), (11823, 26), (13339, 26), (14015, 26), (14363, 26), (14383, 26), (15103, 26), (15515, 26), (15599, 26), (16411, 26), (16431, 26), (16635, 26), (17135, 26), (17659, 26), (18159, 26), (19111, 26), (19135, 26), (19687, 26), (19707, 26), (20207, 26), (21039, 26), (21735, 26), (22555, 26), (22575, 26), (23707, 26), (24571, 26), (24731, 26), (24815, 26), (25851, 26), (26015, 26), (26063, 26), (26351, 26), (26367, 26), (26459, 26), (26619, 26), (27039, 26), (27303, 26), (27675, 26), (27879, 26), (28327, 26), (28351, 26), (28507, 26), (29087, 26), (29231, 26), (30235, 26), (30971, 26), (31471, 26), (32283, 26), (32303, 26), (32763, 26), (32923, 26), (33007, 26), (34255, 26), (34651, 26), (35231, 26), (35279, 26), (35583, 26), (36519, 26), (36543, 26), (36891, 26), (36911, 26), (38427, 26), (39615, 26), (40187, 26), (40351, 26), (40495, 26), (40687, 26), (42215, 26), (43471, 26), (43775, 26), (45083, 26), (45103, 26), (46127, 26), (47099, 26), (47807, 26), (48155, 26), (48379, 26), (48879, 26), (48987, 26), (49567, 26), (50407, 26), (51431, 26), (51451, 26), (51951, 26), (52763, 26), (54319, 26), (55291, 26), (55535, 26), (56315, 26), (56347, 26), (57179, 26), (57759, 26), (58203, 26), (58523, 26), (59623, 26), (59643, 26), (60143, 26), (60571, 26), (60831, 26), (60955, 26), (61979, 26), (62119, 26), (63023, 26), (64047, 26), (64167, 26), (64507, 26)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 16 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map16_1 : ([(559, 26), (767, 26), (859, 26), (1179, 26), (3487, 26), (3535, 26), (4335, 26), (4635, 26), (4775, 26), (4799, 26), (5583, 26), (5823, 26), (6703, 26), (7871, 26), (11727, 26), (11823, 26), (13339, 26), (14015, 26), (14363, 26), (14383, 26), (15103, 26), (15515, 26), (15599, 26), (16411, 26), (16431, 26), (16635, 26), (17135, 26), (17659, 26), (18159, 26), (19111, 26), (19135, 26), (19687, 26), (19707, 26), (20207, 26), (21039, 26), (21735, 26), (22555, 26), (22575, 26), (23707, 26), (24571, 26), (24731, 26), (24815, 26), (25851, 26), (26015, 26), (26063, 26), (26351, 26), (26367, 26), (26459, 26), (26619, 26), (27039, 26), (27303, 26), (27675, 26), (27879, 26), (28327, 26), (28351, 26), (28507, 26), (29087, 26), (29231, 26), (30235, 26), (30971, 26), (31471, 26), (32283, 26), (32303, 26), (32763, 26), (32923, 26), (33007, 26), (34255, 26), (34651, 26), (35231, 26), (35279, 26), (35583, 26), (36519, 26), (36543, 26), (36891, 26), (36911, 26), (38427, 26), (39615, 26), (40187, 26), (40351, 26), (40495, 26), (40687, 26), (42215, 26), (43471, 26), (43775, 26), (45083, 26), (45103, 26), (46127, 26), (47099, 26), (47807, 26), (48155, 26), (48379, 26), (48879, 26), (48987, 26), (49567, 26), (50407, 26), (51431, 26), (51451, 26), (51951, 26), (52763, 26), (54319, 26), (55291, 26), (55535, 26), (56315, 26), (56347, 26), (57179, 26), (57759, 26), (58203, 26), (58523, 26), (59623, 26), (59643, 26), (60143, 26), (60571, 26), (60831, 26), (60955, 26), (61979, 26), (62119, 26), (63023, 26), (64047, 26), (64167, 26), (64507, 26)] : List (ℕ × ℕ)).map Prod.fst =
    ([559, 767, 859, 1179, 3487, 3535, 4335, 4635, 4775, 4799, 5583, 5823, 6703, 7871, 11727, 11823, 13339, 14015, 14363, 14383, 15103, 15515, 15599, 16411, 16431, 16635, 17135, 17659, 18159, 19111, 19135, 19687, 19707, 20207, 21039, 21735, 22555, 22575, 23707, 24571, 24731, 24815, 25851, 26015, 26063, 26351, 26367, 26459, 26619, 27039, 27303, 27675, 27879, 28327, 28351, 28507, 29087, 29231, 30235, 30971, 31471, 32283, 32303, 32763, 32923, 33007, 34255, 34651, 35231, 35279, 35583, 36519, 36543, 36891, 36911, 38427, 39615, 40187, 40351, 40495, 40687, 42215, 43471, 43775, 45083, 45103, 46127, 47099, 47807, 48155, 48379, 48879, 48987, 49567, 50407, 51431, 51451, 51951, 52763, 54319, 55291, 55535, 56315, 56347, 57179, 57759, 58203, 58523, 59623, 59643, 60143, 60571, 60831, 60955, 61979, 62119, 63023, 64047, 64167, 64507] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert12_2 : ∀ p ∈ ([(879, 19), (1231, 19), (1787, 19), (1823, 19), (2351, 19), (2591, 19), (3295, 19), (3559, 19), (3675, 19)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 12 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map12_2 : ([(879, 19), (1231, 19), (1787, 19), (1823, 19), (2351, 19), (2591, 19), (3295, 19), (3559, 19), (3675, 19)] : List (ℕ × ℕ)).map Prod.fst =
    ([879, 1231, 1787, 1823, 2351, 2591, 3295, 3559, 3675] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert13_2 : ∀ p ∈ ([(207, 21), (303, 21), (543, 21), (719, 21), (799, 21), (1191, 21), (1247, 21), (1327, 21), (1567, 21), (1983, 21), (2271, 21), (2331, 21), (3835, 21), (3967, 21), (4859, 21), (5607, 21), (5723, 21), (6631, 21), (6747, 21), (7023, 21), (7375, 21), (7967, 21), (8047, 21)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 13 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map13_2 : ([(207, 21), (303, 21), (543, 21), (719, 21), (799, 21), (1191, 21), (1247, 21), (1327, 21), (1567, 21), (1983, 21), (2271, 21), (2331, 21), (3835, 21), (3967, 21), (4859, 21), (5607, 21), (5723, 21), (6631, 21), (6747, 21), (7023, 21), (7375, 21), (7967, 21), (8047, 21)] : List (ℕ × ℕ)).map Prod.fst =
    ([207, 303, 543, 719, 799, 1191, 1247, 1327, 1567, 1983, 2271, 2331, 3835, 3967, 4859, 5607, 5723, 6631, 6747, 7023, 7375, 7967, 8047] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert15_2 : ∀ p ∈ ([(1903, 24), (2767, 24), (2847, 24), (4031, 24), (6907, 24), (8063, 24), (8795, 24), (9087, 24), (11119, 24), (11567, 24), (11807, 24), (12063, 24), (12143, 24), (12511, 24), (12571, 24), (13007, 24), (13087, 24), (14031, 24), (14271, 24), (15295, 24), (16123, 24), (16871, 24), (17147, 24), (18011, 24), (18639, 24), (19035, 24), (19623, 24), (20783, 24), (21023, 24), (21727, 24), (21807, 24), (22047, 24), (22751, 24), (22811, 24), (23399, 24), (23835, 24), (26087, 24), (27111, 24), (27855, 24), (28879, 24), (29863, 24), (30591, 24), (30887, 24)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 15 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map15_2 : ([(1903, 24), (2767, 24), (2847, 24), (4031, 24), (6907, 24), (8063, 24), (8795, 24), (9087, 24), (11119, 24), (11567, 24), (11807, 24), (12063, 24), (12143, 24), (12511, 24), (12571, 24), (13007, 24), (13087, 24), (14031, 24), (14271, 24), (15295, 24), (16123, 24), (16871, 24), (17147, 24), (18011, 24), (18639, 24), (19035, 24), (19623, 24), (20783, 24), (21023, 24), (21727, 24), (21807, 24), (22047, 24), (22751, 24), (22811, 24), (23399, 24), (23835, 24), (26087, 24), (27111, 24), (27855, 24), (28879, 24), (29863, 24), (30591, 24), (30887, 24)] : List (ℕ × ℕ)).map Prod.fst =
    ([1903, 2767, 2847, 4031, 6907, 8063, 8795, 9087, 11119, 11567, 11807, 12063, 12143, 12511, 12571, 13007, 13087, 14031, 14271, 15295, 16123, 16871, 17147, 18011, 18639, 19035, 19623, 20783, 21023, 21727, 21807, 22047, 22751, 22811, 23399, 23835, 26087, 27111, 27855, 28879, 29863, 30591, 30887] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert16_2 : ∀ p ∈ ([(603, 26), (1627, 26), (2927, 26), (3239, 26), (4319, 26), (4379, 26), (4815, 26), (4895, 26), (4991, 26), (5343, 26), (5423, 26), (5663, 26), (7015, 26), (7103, 26), (7451, 26), (7471, 26), (7711, 26), (7931, 26), (9819, 26), (9935, 26), (10727, 26), (11431, 26), (12495, 26), (12775, 26), (13535, 26), (13615, 26), (13855, 26), (14207, 26), (14503, 26), (14543, 26), (15207, 26), (15643, 26), (18919, 26), (19151, 26), (19231, 26), (20687, 26), (22399, 26), (22695, 26), (25471, 26), (25599, 26), (27343, 26), (27423, 26), (27951, 26), (28191, 26), (28447, 26), (28527, 26), (29631, 26), (30415, 26), (30575, 26), (30655, 26), (32703, 26), (33255, 26), (33531, 26), (33663, 26), (35023, 26), (35419, 26), (35579, 26), (36143, 26), (36383, 26), (36639, 26), (36719, 26), (37167, 26), (37407, 26), (37467, 26), (37735, 26), (38171, 26), (38607, 26), (38847, 26), (39135, 26), (39195, 26), (41183, 26), (41243, 26), (41447, 26), (41723, 26), (42471, 26), (43215, 26), (43611, 26), (43967, 26), (44239, 26), (45223, 26), (45359, 26), (45599, 26), (46247, 26), (47327, 26), (47387, 26), (48295, 26), (50663, 26), (51055, 26), (52071, 26), (52431, 26), (52507, 26), (53183, 26), (54439, 26), (56059, 26), (56191, 26), (57215, 26), (57947, 26), (59247, 26), (59263, 26), (59559, 26), (60271, 26), (61135, 26), (61375, 26), (61663, 26), (61723, 26), (62159, 26), (62239, 26), (63335, 26), (64207, 26), (64251, 26), (64287, 26), (64447, 26), (65275, 26), (65407, 26)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 16 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map16_2 : ([(603, 26), (1627, 26), (2927, 26), (3239, 26), (4319, 26), (4379, 26), (4815, 26), (4895, 26), (4991, 26), (5343, 26), (5423, 26), (5663, 26), (7015, 26), (7103, 26), (7451, 26), (7471, 26), (7711, 26), (7931, 26), (9819, 26), (9935, 26), (10727, 26), (11431, 26), (12495, 26), (12775, 26), (13535, 26), (13615, 26), (13855, 26), (14207, 26), (14503, 26), (14543, 26), (15207, 26), (15643, 26), (18919, 26), (19151, 26), (19231, 26), (20687, 26), (22399, 26), (22695, 26), (25471, 26), (25599, 26), (27343, 26), (27423, 26), (27951, 26), (28191, 26), (28447, 26), (28527, 26), (29631, 26), (30415, 26), (30575, 26), (30655, 26), (32703, 26), (33255, 26), (33531, 26), (33663, 26), (35023, 26), (35419, 26), (35579, 26), (36143, 26), (36383, 26), (36639, 26), (36719, 26), (37167, 26), (37407, 26), (37467, 26), (37735, 26), (38171, 26), (38607, 26), (38847, 26), (39135, 26), (39195, 26), (41183, 26), (41243, 26), (41447, 26), (41723, 26), (42471, 26), (43215, 26), (43611, 26), (43967, 26), (44239, 26), (45223, 26), (45359, 26), (45599, 26), (46247, 26), (47327, 26), (47387, 26), (48295, 26), (50663, 26), (51055, 26), (52071, 26), (52431, 26), (52507, 26), (53183, 26), (54439, 26), (56059, 26), (56191, 26), (57215, 26), (57947, 26), (59247, 26), (59263, 26), (59559, 26), (60271, 26), (61135, 26), (61375, 26), (61663, 26), (61723, 26), (62159, 26), (62239, 26), (63335, 26), (64207, 26), (64251, 26), (64287, 26), (64447, 26), (65275, 26), (65407, 26)] : List (ℕ × ℕ)).map Prod.fst =
    ([603, 1627, 2927, 3239, 4319, 4379, 4815, 4895, 4991, 5343, 5423, 5663, 7015, 7103, 7451, 7471, 7711, 7931, 9819, 9935, 10727, 11431, 12495, 12775, 13535, 13615, 13855, 14207, 14503, 14543, 15207, 15643, 18919, 19151, 19231, 20687, 22399, 22695, 25471, 25599, 27343, 27423, 27951, 28191, 28447, 28527, 29631, 30415, 30575, 30655, 32703, 33255, 33531, 33663, 35023, 35419, 35579, 36143, 36383, 36639, 36719, 37167, 37407, 37467, 37735, 38171, 38607, 38847, 39135, 39195, 41183, 41243, 41447, 41723, 42471, 43215, 43611, 43967, 44239, 45223, 45359, 45599, 46247, 47327, 47387, 48295, 50663, 51055, 52071, 52431, 52507, 53183, 54439, 56059, 56191, 57215, 57947, 59247, 59263, 59559, 60271, 61135, 61375, 61663, 61723, 62159, 62239, 63335, 64207, 64251, 64287, 64447, 65275, 65407] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert12_3 : ∀ p ∈ ([(383, 19), (615, 19), (935, 19), (1855, 19), (2031, 19), (2975, 19)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 12 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map12_3 : ([(383, 19), (615, 19), (935, 19), (1855, 19), (2031, 19), (2975, 19)] : List (ℕ × ℕ)).map Prod.fst =
    ([383, 615, 935, 1855, 2031, 2975] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert13_3 : ∀ p ∈ ([(2431, 21), (2663, 21), (3455, 21), (3687, 21), (3903, 21), (4079, 21), (4223, 21), (4455, 21), (4927, 21), (5023, 21), (5103, 21), (5439, 21), (5615, 21), (5787, 21), (6047, 21), (7079, 21), (7259, 21), (7911, 21), (8103, 21)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 13 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map13_3 : ([(2431, 21), (2663, 21), (3455, 21), (3687, 21), (3903, 21), (4079, 21), (4223, 21), (4455, 21), (4927, 21), (5023, 21), (5103, 21), (5439, 21), (5615, 21), (5787, 21), (6047, 21), (7079, 21), (7259, 21), (7911, 21), (8103, 21)] : List (ℕ × ℕ)).map Prod.fst =
    ([2431, 2663, 3455, 3687, 3903, 4079, 4223, 4455, 4927, 5023, 5103, 5439, 5615, 5787, 6047, 7079, 7259, 7911, 8103] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert15_3 : ∀ p ∈ ([(127, 24), (831, 24), (1151, 24), (2983, 24), (3163, 24), (4007, 24), (4187, 24), (5631, 24), (6503, 24), (6759, 24), (7487, 24), (7783, 24), (9711, 24), (9959, 24), (10735, 24), (13695, 24), (15343, 24), (16027, 24), (16287, 24), (16743, 24), (17727, 24), (17767, 24), (18751, 24), (20199, 24), (20927, 24), (21223, 24), (22655, 24), (22911, 24), (23359, 24), (23935, 24), (24559, 24), (25503, 24), (25583, 24), (25691, 24), (26267, 24), (26527, 24), (26535, 24), (27291, 24), (29467, 24), (30311, 24), (32239, 24), (32575, 24)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 15 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map15_3 : ([(127, 24), (831, 24), (1151, 24), (2983, 24), (3163, 24), (4007, 24), (4187, 24), (5631, 24), (6503, 24), (6759, 24), (7487, 24), (7783, 24), (9711, 24), (9959, 24), (10735, 24), (13695, 24), (15343, 24), (16027, 24), (16287, 24), (16743, 24), (17727, 24), (17767, 24), (18751, 24), (20199, 24), (20927, 24), (21223, 24), (22655, 24), (22911, 24), (23359, 24), (23935, 24), (24559, 24), (25503, 24), (25583, 24), (25691, 24), (26267, 24), (26527, 24), (26535, 24), (27291, 24), (29467, 24), (30311, 24), (32239, 24), (32575, 24)] : List (ℕ × ℕ)).map Prod.fst =
    ([127, 831, 1151, 2983, 3163, 4007, 4187, 5631, 6503, 6759, 7487, 7783, 9711, 9959, 10735, 13695, 15343, 16027, 16287, 16743, 17727, 17767, 18751, 20199, 20927, 21223, 22655, 22911, 23359, 23935, 24559, 25503, 25583, 25691, 26267, 26527, 26535, 27291, 29467, 30311, 32239, 32575] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert16_3 : ∀ p ∈ ([(359, 26), (1519, 26), (1535, 26), (2367, 26), (2407, 26), (2495, 26), (2791, 26), (3815, 26), (5863, 26), (6639, 26), (6975, 26), (7551, 26), (7835, 26), (8095, 26), (8551, 26), (9119, 26), (9199, 26), (9599, 26), (10151, 26), (10559, 26), (10907, 26), (11035, 26), (11247, 26), (12007, 26), (12799, 26), (13671, 26), (13927, 26), (15167, 26), (15487, 26), (15743, 26), (15855, 26), (16191, 26), (16511, 26), (16831, 26), (17127, 26), (17311, 26), (17391, 26), (18343, 26), (18523, 26), (18559, 26), (19099, 26), (19367, 26), (19547, 26), (21595, 26), (22015, 26), (22119, 26), (22887, 26), (23143, 26), (24047, 26), (24383, 26), (24703, 26), (25371, 26), (26343, 26), (27119, 26), (27559, 26), (27739, 26), (28095, 26), (29823, 26), (30079, 26), (30207, 26), (31079, 26), (31335, 26), (31727, 26), (32859, 26), (33087, 26), (34111, 26), (34151, 26), (34535, 26), (35311, 26), (36159, 26), (36635, 26), (37311, 26), (37607, 26), (38271, 26), (39039, 26), (39295, 26), (39919, 26), (40943, 26), (41627, 26), (42075, 26), (42303, 26), (42343, 26), (42651, 26), (42911, 26), (44699, 26), (44959, 26), (45503, 26), (45799, 26), (45851, 26), (47231, 26), (47423, 26), (47487, 26), (49135, 26), (49983, 26), (50267, 26), (50303, 26), (50843, 26), (51103, 26), (52031, 26), (52735, 26), (53159, 26), (53339, 26), (54043, 26), (55207, 26), (55963, 26), (56639, 26), (56935, 26), (57839, 26), (58175, 26), (58495, 26), (58863, 26), (58983, 26), (60911, 26), (61351, 26), (61531, 26), (64831, 26), (64871, 26), (65127, 26), (65179, 26), (65439, 26)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 16 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map16_3 : ([(359, 26), (1519, 26), (1535, 26), (2367, 26), (2407, 26), (2495, 26), (2791, 26), (3815, 26), (5863, 26), (6639, 26), (6975, 26), (7551, 26), (7835, 26), (8095, 26), (8551, 26), (9119, 26), (9199, 26), (9599, 26), (10151, 26), (10559, 26), (10907, 26), (11035, 26), (11247, 26), (12007, 26), (12799, 26), (13671, 26), (13927, 26), (15167, 26), (15487, 26), (15743, 26), (15855, 26), (16191, 26), (16511, 26), (16831, 26), (17127, 26), (17311, 26), (17391, 26), (18343, 26), (18523, 26), (18559, 26), (19099, 26), (19367, 26), (19547, 26), (21595, 26), (22015, 26), (22119, 26), (22887, 26), (23143, 26), (24047, 26), (24383, 26), (24703, 26), (25371, 26), (26343, 26), (27119, 26), (27559, 26), (27739, 26), (28095, 26), (29823, 26), (30079, 26), (30207, 26), (31079, 26), (31335, 26), (31727, 26), (32859, 26), (33087, 26), (34111, 26), (34151, 26), (34535, 26), (35311, 26), (36159, 26), (36635, 26), (37311, 26), (37607, 26), (38271, 26), (39039, 26), (39295, 26), (39919, 26), (40943, 26), (41627, 26), (42075, 26), (42303, 26), (42343, 26), (42651, 26), (42911, 26), (44699, 26), (44959, 26), (45503, 26), (45799, 26), (45851, 26), (47231, 26), (47423, 26), (47487, 26), (49135, 26), (49983, 26), (50267, 26), (50303, 26), (50843, 26), (51103, 26), (52031, 26), (52735, 26), (53159, 26), (53339, 26), (54043, 26), (55207, 26), (55963, 26), (56639, 26), (56935, 26), (57839, 26), (58175, 26), (58495, 26), (58863, 26), (58983, 26), (60911, 26), (61351, 26), (61531, 26), (64831, 26), (64871, 26), (65127, 26), (65179, 26), (65439, 26)] : List (ℕ × ℕ)).map Prod.fst =
    ([359, 1519, 1535, 2367, 2407, 2495, 2791, 3815, 5863, 6639, 6975, 7551, 7835, 8095, 8551, 9119, 9199, 9599, 10151, 10559, 10907, 11035, 11247, 12007, 12799, 13671, 13927, 15167, 15487, 15743, 15855, 16191, 16511, 16831, 17127, 17311, 17391, 18343, 18523, 18559, 19099, 19367, 19547, 21595, 22015, 22119, 22887, 23143, 24047, 24383, 24703, 25371, 26343, 27119, 27559, 27739, 28095, 29823, 30079, 30207, 31079, 31335, 31727, 32859, 33087, 34111, 34151, 34535, 35311, 36159, 36635, 37311, 37607, 38271, 39039, 39295, 39919, 40943, 41627, 42075, 42303, 42343, 42651, 42911, 44699, 44959, 45503, 45799, 45851, 47231, 47423, 47487, 49135, 49983, 50267, 50303, 50843, 51103, 52031, 52735, 53159, 53339, 54043, 55207, 55963, 56639, 56935, 57839, 58175, 58495, 58863, 58983, 60911, 61351, 61531, 64831, 64871, 65127, 65179, 65439] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert12_4 : ∀ p ∈ ([(1087, 19), (1435, 19), (1647, 19), (2239, 19), (3143, 19), (3911, 19), (4063, 19)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 12 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map12_4 : ([(1087, 19), (1435, 19), (1647, 19), (2239, 19), (3143, 19), (3911, 19), (4063, 19)] : List (ℕ × ℕ)).map Prod.fst =
    ([1087, 1435, 1647, 2239, 3143, 3911, 4063] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert13_4 : ∀ p ∈ ([(191, 21), (255, 21), (623, 21), (1135, 21), (1215, 21), (2015, 21), (2079, 21), (3039, 21), (3135, 21), (3483, 21), (3551, 21), (4159, 21), (4199, 21), (4507, 21), (5191, 21), (5959, 21), (6215, 21), (6815, 21), (6983, 21), (7495, 21), (7791, 21)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 13 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map13_4 : ([(191, 21), (255, 21), (623, 21), (1135, 21), (1215, 21), (2015, 21), (2079, 21), (3039, 21), (3135, 21), (3483, 21), (3551, 21), (4159, 21), (4199, 21), (4507, 21), (5191, 21), (5959, 21), (6215, 21), (6815, 21), (6983, 21), (7495, 21), (7791, 21)] : List (ℕ × ℕ)).map Prod.fst =
    ([191, 255, 623, 1135, 1215, 2015, 2079, 3039, 3135, 3483, 3551, 4159, 4199, 4507, 5191, 5959, 6215, 6815, 6983, 7495, 7791] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert15_4 : ∀ p ∈ ([(411, 24), (839, 24), (1095, 24), (2119, 24), (2303, 24), (2719, 24), (3743, 24), (4287, 24), (5231, 24), (5311, 24), (5599, 24), (6175, 24), (6255, 24), (6783, 24), (7199, 24), (9375, 24), (10055, 24), (10863, 24), (11079, 24), (12543, 24), (13567, 24), (14399, 24), (14439, 24), (15839, 24), (16863, 24), (17735, 24), (20079, 24), (21103, 24), (21471, 24), (22939, 24), (23615, 24), (24639, 24), (24647, 24), (24679, 24), (25247, 24), (25703, 24), (27759, 24), (27839, 24), (27975, 24), (28703, 24), (28999, 24), (30687, 24), (31711, 24), (32155, 24)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 15 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map15_4 : ([(411, 24), (839, 24), (1095, 24), (2119, 24), (2303, 24), (2719, 24), (3743, 24), (4287, 24), (5231, 24), (5311, 24), (5599, 24), (6175, 24), (6255, 24), (6783, 24), (7199, 24), (9375, 24), (10055, 24), (10863, 24), (11079, 24), (12543, 24), (13567, 24), (14399, 24), (14439, 24), (15839, 24), (16863, 24), (17735, 24), (20079, 24), (21103, 24), (21471, 24), (22939, 24), (23615, 24), (24639, 24), (24647, 24), (24679, 24), (25247, 24), (25703, 24), (27759, 24), (27839, 24), (27975, 24), (28703, 24), (28999, 24), (30687, 24), (31711, 24), (32155, 24)] : List (ℕ × ℕ)).map Prod.fst =
    ([411, 839, 1095, 2119, 2303, 2719, 3743, 4287, 5231, 5311, 5599, 6175, 6255, 6783, 7199, 9375, 10055, 10863, 11079, 12543, 13567, 14399, 14439, 15839, 16863, 17735, 20079, 21103, 21471, 22939, 23615, 24639, 24647, 24679, 25247, 25703, 27759, 27839, 27975, 28703, 28999, 30687, 31711, 32155] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert16_4 : ∀ p ∈ ([(479, 26), (1183, 26), (1351, 26), (2671, 26), (2687, 26), (2887, 26), (3103, 26), (3695, 26), (5087, 26), (5375, 26), (6207, 26), (6247, 26), (6555, 26), (7231, 26), (8263, 26), (8671, 26), (8863, 26), (9319, 26), (9543, 26), (11887, 26), (12319, 26), (12615, 26), (13279, 26), (13951, 26), (14303, 26), (14747, 26), (15423, 26), (15771, 26), (16455, 26), (17055, 26), (17223, 26), (17479, 26), (17511, 26), (20127, 26), (20511, 26), (20591, 26), (20807, 26), (21615, 26), (21695, 26), (22495, 26), (23167, 26), (23583, 26), (23663, 26), (23711, 26), (23743, 26), (23963, 26), (25415, 26), (25671, 26), (26439, 26), (27903, 26), (28319, 26), (28927, 26), (29807, 26), (29887, 26), (30975, 26), (31199, 26), (31359, 26), (31775, 26), (32223, 26), (34271, 26), (34631, 26), (34927, 26), (37119, 26), (37487, 26), (38047, 26), (39535, 26), (40039, 26), (40415, 26), (41023, 26), (41063, 26), (42239, 26), (43071, 26), (43111, 26), (43335, 26), (44143, 26), (44223, 26), (44359, 26), (45535, 26), (45679, 26), (46407, 26), (48095, 26), (49215, 26), (49255, 26), (49311, 26), (49563, 26), (50143, 26), (50847, 26), (51271, 26), (51455, 26), (51611, 26), (51871, 26), (52335, 26), (52415, 26), (52551, 26), (53319, 26), (53439, 26), (53887, 26), (53919, 26), (54303, 26), (54375, 26), (54751, 26), (55327, 26), (55407, 26), (56287, 26), (57375, 26), (57671, 26), (57755, 26), (58527, 26), (59463, 26), (59647, 26), (60015, 26), (60063, 26), (60231, 26), (61631, 26), (62279, 26), (62719, 26), (62943, 26), (63519, 26), (63551, 26), (63591, 26), (63599, 26), (65183, 26)] : List (ℕ × ℕ)),
    1 ≤ p.2 ∧ p.2 ≤ 40 ∧ ((Finset.range (p.2 - 1)).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card < 16 ∧
      3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card < 2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ∧
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * collatzStep^[p.2] p.1 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card * p.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma map16_4 : ([(479, 26), (1183, 26), (1351, 26), (2671, 26), (2687, 26), (2887, 26), (3103, 26), (3695, 26), (5087, 26), (5375, 26), (6207, 26), (6247, 26), (6555, 26), (7231, 26), (8263, 26), (8671, 26), (8863, 26), (9319, 26), (9543, 26), (11887, 26), (12319, 26), (12615, 26), (13279, 26), (13951, 26), (14303, 26), (14747, 26), (15423, 26), (15771, 26), (16455, 26), (17055, 26), (17223, 26), (17479, 26), (17511, 26), (20127, 26), (20511, 26), (20591, 26), (20807, 26), (21615, 26), (21695, 26), (22495, 26), (23167, 26), (23583, 26), (23663, 26), (23711, 26), (23743, 26), (23963, 26), (25415, 26), (25671, 26), (26439, 26), (27903, 26), (28319, 26), (28927, 26), (29807, 26), (29887, 26), (30975, 26), (31199, 26), (31359, 26), (31775, 26), (32223, 26), (34271, 26), (34631, 26), (34927, 26), (37119, 26), (37487, 26), (38047, 26), (39535, 26), (40039, 26), (40415, 26), (41023, 26), (41063, 26), (42239, 26), (43071, 26), (43111, 26), (43335, 26), (44143, 26), (44223, 26), (44359, 26), (45535, 26), (45679, 26), (46407, 26), (48095, 26), (49215, 26), (49255, 26), (49311, 26), (49563, 26), (50143, 26), (50847, 26), (51271, 26), (51455, 26), (51611, 26), (51871, 26), (52335, 26), (52415, 26), (52551, 26), (53319, 26), (53439, 26), (53887, 26), (53919, 26), (54303, 26), (54375, 26), (54751, 26), (55327, 26), (55407, 26), (56287, 26), (57375, 26), (57671, 26), (57755, 26), (58527, 26), (59463, 26), (59647, 26), (60015, 26), (60063, 26), (60231, 26), (61631, 26), (62279, 26), (62719, 26), (62943, 26), (63519, 26), (63551, 26), (63591, 26), (63599, 26), (65183, 26)] : List (ℕ × ℕ)).map Prod.fst =
    ([479, 1183, 1351, 2671, 2687, 2887, 3103, 3695, 5087, 5375, 6207, 6247, 6555, 7231, 8263, 8671, 8863, 9319, 9543, 11887, 12319, 12615, 13279, 13951, 14303, 14747, 15423, 15771, 16455, 17055, 17223, 17479, 17511, 20127, 20511, 20591, 20807, 21615, 21695, 22495, 23167, 23583, 23663, 23711, 23743, 23963, 25415, 25671, 26439, 27903, 28319, 28927, 29807, 29887, 30975, 31199, 31359, 31775, 32223, 34271, 34631, 34927, 37119, 37487, 38047, 39535, 40039, 40415, 41023, 41063, 42239, 43071, 43111, 43335, 44143, 44223, 44359, 45535, 45679, 46407, 48095, 49215, 49255, 49311, 49563, 50143, 50847, 51271, 51455, 51611, 51871, 52335, 52415, 52551, 53319, 53439, 53887, 53919, 54303, 54375, 54751, 55327, 55407, 56287, 57375, 57671, 57755, 58527, 59463, 59647, 60015, 60063, 60231, 61631, 62279, 62719, 62943, 63519, 63551, 63591, 63599, 65183] : List ℕ) := by
  decide +kernel

lemma split1024 : ∀ x ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ),
    x ∈ ([27, 47, 155, 231, 239, 251, 415, 463, 539, 559, 679, 703, 751, 767, 859, 1019] : List ℕ) ∨ x ∈ ([167, 207, 223, 283, 303, 487, 543, 603, 719, 763, 799, 871, 879, 895, 959, 1023] : List ℕ) ∨ x ∈ ([91, 127, 319, 359, 383, 447, 495, 511, 615, 667, 743, 795, 831, 927, 935, 1007] : List ℕ) ∨ x ∈ ([31, 63, 71, 103, 111, 159, 191, 255, 327, 411, 479, 623, 639, 671, 839, 991] : List ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n k b o e c hn h1024 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have hpre := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.prefix_eq_collatz n k b o e c ho0 he0 hc0 hcount hInt hParity
  rcases split1024 _ h1024 with g | g | g | g
  · by_cases a12 : n % 4096 ∈ ([231, 463, 1019, 1703, 2203, 2587, 2907, 3119] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 12 100000 _ cert12_1
        (by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, map12_1]; exact a12) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a13 : n % 8192 ∈ ([539, 679, 1071, 1563, 1727, 2075, 2095, 2607, 3067, 4091, 4251, 4955, 5275, 5371, 5871, 5979, 6375, 6559, 6607, 7399, 7631, 7847] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 13 100000 _ cert13_1
        (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, map13_1]; exact a13) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a15 : n % 32768 ∈ ([415, 1275, 1775, 2279, 2299, 2727, 2799, 3303, 3611, 4655, 7163, 8187, 8347, 8431, 9051, 9371, 9679, 10075, 10655, 11679, 11943, 11967, 12827, 12967, 13851, 14895, 15919, 18895, 19199, 19919, 20507, 20527, 22207, 23231, 23803, 24303, 25831, 29743, 30715, 30747, 30767, 31771, 31899, 32603] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 15 100000 _ cert15_1
        (by rw [show (2 : ℕ) ^ 15 = 32768 by norm_num, map15_1]; exact a15) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a16 : n % 65536 ∈ ([559, 767, 859, 1179, 3487, 3535, 4335, 4635, 4775, 4799, 5583, 5823, 6703, 7871, 11727, 11823, 13339, 14015, 14363, 14383, 15103, 15515, 15599, 16411, 16431, 16635, 17135, 17659, 18159, 19111, 19135, 19687, 19707, 20207, 21039, 21735, 22555, 22575, 23707, 24571, 24731, 24815, 25851, 26015, 26063, 26351, 26367, 26459, 26619, 27039, 27303, 27675, 27879, 28327, 28351, 28507, 29087, 29231, 30235, 30971, 31471, 32283, 32303, 32763, 32923, 33007, 34255, 34651, 35231, 35279, 35583, 36519, 36543, 36891, 36911, 38427, 39615, 40187, 40351, 40495, 40687, 42215, 43471, 43775, 45083, 45103, 46127, 47099, 47807, 48155, 48379, 48879, 48987, 49567, 50407, 51431, 51451, 51951, 52763, 54319, 55291, 55535, 56315, 56347, 57179, 57759, 58203, 58523, 59623, 59643, 60143, 60571, 60831, 60955, 61979, 62119, 63023, 64047, 64167, 64507] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 16 100000 _ cert16_1
        (by rw [show (2 : ℕ) ^ 16 = 65536 by norm_num, map16_1]; exact a16) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    exact h1 n k b o e c hn g a12 a13 a15 a16 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  · by_cases a12 : n % 4096 ∈ ([879, 1231, 1787, 1823, 2351, 2591, 3295, 3559, 3675] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 12 100000 _ cert12_2
        (by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, map12_2]; exact a12) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a13 : n % 8192 ∈ ([207, 303, 543, 719, 799, 1191, 1247, 1327, 1567, 1983, 2271, 2331, 3835, 3967, 4859, 5607, 5723, 6631, 6747, 7023, 7375, 7967, 8047] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 13 100000 _ cert13_2
        (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, map13_2]; exact a13) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a15 : n % 32768 ∈ ([1903, 2767, 2847, 4031, 6907, 8063, 8795, 9087, 11119, 11567, 11807, 12063, 12143, 12511, 12571, 13007, 13087, 14031, 14271, 15295, 16123, 16871, 17147, 18011, 18639, 19035, 19623, 20783, 21023, 21727, 21807, 22047, 22751, 22811, 23399, 23835, 26087, 27111, 27855, 28879, 29863, 30591, 30887] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 15 100000 _ cert15_2
        (by rw [show (2 : ℕ) ^ 15 = 32768 by norm_num, map15_2]; exact a15) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a16 : n % 65536 ∈ ([603, 1627, 2927, 3239, 4319, 4379, 4815, 4895, 4991, 5343, 5423, 5663, 7015, 7103, 7451, 7471, 7711, 7931, 9819, 9935, 10727, 11431, 12495, 12775, 13535, 13615, 13855, 14207, 14503, 14543, 15207, 15643, 18919, 19151, 19231, 20687, 22399, 22695, 25471, 25599, 27343, 27423, 27951, 28191, 28447, 28527, 29631, 30415, 30575, 30655, 32703, 33255, 33531, 33663, 35023, 35419, 35579, 36143, 36383, 36639, 36719, 37167, 37407, 37467, 37735, 38171, 38607, 38847, 39135, 39195, 41183, 41243, 41447, 41723, 42471, 43215, 43611, 43967, 44239, 45223, 45359, 45599, 46247, 47327, 47387, 48295, 50663, 51055, 52071, 52431, 52507, 53183, 54439, 56059, 56191, 57215, 57947, 59247, 59263, 59559, 60271, 61135, 61375, 61663, 61723, 62159, 62239, 63335, 64207, 64251, 64287, 64447, 65275, 65407] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 16 100000 _ cert16_2
        (by rw [show (2 : ℕ) ^ 16 = 65536 by norm_num, map16_2]; exact a16) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    exact h2 n k b o e c hn g a12 a13 a15 a16 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  · by_cases a12 : n % 4096 ∈ ([383, 615, 935, 1855, 2031, 2975] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 12 100000 _ cert12_3
        (by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, map12_3]; exact a12) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a13 : n % 8192 ∈ ([2431, 2663, 3455, 3687, 3903, 4079, 4223, 4455, 4927, 5023, 5103, 5439, 5615, 5787, 6047, 7079, 7259, 7911, 8103] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 13 100000 _ cert13_3
        (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, map13_3]; exact a13) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a15 : n % 32768 ∈ ([127, 831, 1151, 2983, 3163, 4007, 4187, 5631, 6503, 6759, 7487, 7783, 9711, 9959, 10735, 13695, 15343, 16027, 16287, 16743, 17727, 17767, 18751, 20199, 20927, 21223, 22655, 22911, 23359, 23935, 24559, 25503, 25583, 25691, 26267, 26527, 26535, 27291, 29467, 30311, 32239, 32575] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 15 100000 _ cert15_3
        (by rw [show (2 : ℕ) ^ 15 = 32768 by norm_num, map15_3]; exact a15) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a16 : n % 65536 ∈ ([359, 1519, 1535, 2367, 2407, 2495, 2791, 3815, 5863, 6639, 6975, 7551, 7835, 8095, 8551, 9119, 9199, 9599, 10151, 10559, 10907, 11035, 11247, 12007, 12799, 13671, 13927, 15167, 15487, 15743, 15855, 16191, 16511, 16831, 17127, 17311, 17391, 18343, 18523, 18559, 19099, 19367, 19547, 21595, 22015, 22119, 22887, 23143, 24047, 24383, 24703, 25371, 26343, 27119, 27559, 27739, 28095, 29823, 30079, 30207, 31079, 31335, 31727, 32859, 33087, 34111, 34151, 34535, 35311, 36159, 36635, 37311, 37607, 38271, 39039, 39295, 39919, 40943, 41627, 42075, 42303, 42343, 42651, 42911, 44699, 44959, 45503, 45799, 45851, 47231, 47423, 47487, 49135, 49983, 50267, 50303, 50843, 51103, 52031, 52735, 53159, 53339, 54043, 55207, 55963, 56639, 56935, 57839, 58175, 58495, 58863, 58983, 60911, 61351, 61531, 64831, 64871, 65127, 65179, 65439] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 16 100000 _ cert16_3
        (by rw [show (2 : ℕ) ^ 16 = 65536 by norm_num, map16_3]; exact a16) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    exact h3 n k b o e c hn g a12 a13 a15 a16 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  · by_cases a12 : n % 4096 ∈ ([1087, 1435, 1647, 2239, 3143, 3911, 4063] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 12 100000 _ cert12_4
        (by rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, map12_4]; exact a12) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a13 : n % 8192 ∈ ([191, 255, 623, 1135, 1215, 2015, 2079, 3039, 3135, 3483, 3551, 4159, 4199, 4507, 5191, 5959, 6215, 6815, 6983, 7495, 7791] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 13 100000 _ cert13_4
        (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, map13_4]; exact a13) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a15 : n % 32768 ∈ ([411, 839, 1095, 2119, 2303, 2719, 3743, 4287, 5231, 5311, 5599, 6175, 6255, 6783, 7199, 9375, 10055, 10863, 11079, 12543, 13567, 14399, 14439, 15839, 16863, 17735, 20079, 21103, 21471, 22939, 23615, 24639, 24647, 24679, 25247, 25703, 27759, 27839, 27975, 28703, 28999, 30687, 31711, 32155] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 15 100000 _ cert15_4
        (by rw [show (2 : ℕ) ^ 15 = 32768 by norm_num, map15_4]; exact a15) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    by_cases a16 : n % 65536 ∈ ([479, 1183, 1351, 2671, 2687, 2887, 3103, 3695, 5087, 5375, 6207, 6247, 6555, 7231, 8263, 8671, 8863, 9319, 9543, 11887, 12319, 12615, 13279, 13951, 14303, 14747, 15423, 15771, 16455, 17055, 17223, 17479, 17511, 20127, 20511, 20591, 20807, 21615, 21695, 22495, 23167, 23583, 23663, 23711, 23743, 23963, 25415, 25671, 26439, 27903, 28319, 28927, 29807, 29887, 30975, 31199, 31359, 31775, 32223, 34271, 34631, 34927, 37119, 37487, 38047, 39535, 40039, 40415, 41023, 41063, 42239, 43071, 43111, 43335, 44143, 44223, 44359, 45535, 45679, 46407, 48095, 49215, 49255, 49311, 49563, 50143, 50847, 51271, 51455, 51611, 51871, 52335, 52415, 52551, 53319, 53439, 53887, 53919, 54303, 54375, 54751, 55327, 55407, 56287, 57375, 57671, 57755, 58527, 59463, 59647, 60015, 60063, 60231, 61631, 62279, 62719, 62943, 63519, 63551, 63591, 63599, 65183] : List ℕ)
    · obtain ⟨m, hm, hlt⟩ := sv_descend n 16 100000 _ cert16_4
        (by rw [show (2 : ℕ) ^ 16 = 65536 by norm_num, map16_4]; exact a16) (by omega)
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
    exact h4 n k b o e c hn g a12 a13 a15 a16 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1
