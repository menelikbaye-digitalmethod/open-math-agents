import OMAStatements.S_oeis_a372457

namespace OMA.R_oeis_a372457_R2

def H1 : Prop := ∀ exponent prime : ℕ, 128 < exponent → prime ∈ [13, 19] →
  sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤
    sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1}

def H2 : Prop := ∀ exponent prime : ℕ, 128 < exponent → prime ∈ [31, 37, 43] →
  sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤
    sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1}

theorem lifting_step {prime seed correction modulus root : ℕ} (pos : 0 < prime) (short : root < modulus)
    (residue : root ≡ seed [MOD prime]) (divides : modulus ∣ root ^ 2 + root + 1) (factor : prime ∣ modulus)
    (inverse : prime ∣ 1 + correction * (2 * seed + 1)) :
    let digit := correction * ((root ^ 2 + root + 1) / modulus) % prime
    let next := root + modulus * digit
    next < modulus * prime ∧ next ≡ seed [MOD prime] ∧ modulus * prime ∣ next ^ 2 + next + 1 := by
  let quotient := (root ^ 2 + root + 1) / modulus
  let digit := correction * quotient % prime
  have exactQuot : root ^ 2 + root + 1 = modulus * quotient := (Nat.mul_div_cancel' divides).symm
  have dz : prime ∣ modulus * digit := dvd_mul_of_dvd_left factor _
  have dz' : prime ∣ modulus * digit ^ 2 := dvd_mul_of_dvd_left factor _
  have dm : digit ≡ correction * quotient [MOD prime] := Nat.mod_modEq _ _
  have rm : 2 * root + 1 ≡ 2 * seed + 1 [MOD prime] := (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  have multiple : prime ∣ quotient + correction * quotient * (2 * seed + 1) := by
    rw [show quotient + correction * quotient * (2 * seed + 1) = (1 + correction * (2 * seed + 1)) * quotient by ring]
    exact dvd_mul_of_dvd_left inverse quotient
  have core : prime ∣ quotient + digit * (2 * root + 1) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.rfl.add (dm.mul rm)).trans (Nat.modEq_zero_iff_dvd.mpr multiple))
  have larger := dvd_add core dz'
  have shortDigit : digit + 1 ≤ prime := Nat.mod_lt _ pos
  change root + modulus * digit < modulus * prime ∧ root + modulus * digit ≡ seed [MOD prime] ∧
    modulus * prime ∣ (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      root + modulus * digit < modulus + modulus * digit := Nat.add_lt_add_right short _
      _ = modulus * (digit + 1) := by ring
      _ ≤ modulus * prime := Nat.mul_le_mul_left _ shortDigit
  · simpa using residue.add (Nat.modEq_zero_iff_dvd.mpr dz)
  · rw [show (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1 = modulus * (quotient + digit * (2 * root + 1) + modulus * digit ^ 2) by
      calc
        _ = (root ^ 2 + root + 1) + modulus * (digit * (2 * root + 1) + modulus * digit ^ 2) := by ring
        _ = _ := by rw [exactQuot]; ring]
    exact Nat.mul_dvd_mul_left _ larger

theorem roots_exist {prime seed correction : ℕ} (pos : 0 < prime) (small : seed < prime)
    (initial : prime ∣ seed ^ 2 + seed + 1) (inverse : prime ∣ 1 + correction * (2 * seed + 1)) (index : ℕ) :
    ∃ root < prime ^ (index + 1), root ≡ seed [MOD prime] ∧ prime ^ (index + 1) ∣ root ^ 2 + root + 1 := by
  induction index with
  | zero => exact ⟨seed, by simpa using small, Nat.ModEq.rfl, by simpa using initial⟩
  | succ index ih =>
    obtain ⟨root, short, residue, divides⟩ := ih
    have next := lifting_step pos short residue divides (dvd_pow_self prime (by omega)) inverse
    rw [pow_succ prime (index + 1)]
    exact ⟨_, next⟩

theorem symmetric_least {prime exponent root : ℕ} (hp : prime.Prime) (lo : root < prime ^ exponent)
    (hit : prime ^ exponent ∣ root ^ 2 + root + 1) (simple : ¬ prime ∣ 2 * root + 1) :
    IsLeast {value : ℕ | prime ^ exponent ∣ value ^ 2 + value + 1} (min root (prime ^ exponent - 1 - root)) := by
  let modulus := prime ^ exponent
  let other := modulus - 1 - root
  change IsLeast {value : ℕ | modulus ∣ value ^ 2 + value + 1} (min root other)
  have ends : other + root + 1 = modulus := by dsimp [other, modulus]; omega
  have shifted : other ^ 2 + other + 1 + modulus * root = root ^ 2 + root + 1 + modulus * other := by
    rw [← ends]; ring
  have pair : modulus ∣ other ^ 2 + other + 1 := by
    have both : modulus ∣ other ^ 2 + other + 1 + modulus * root := shifted ▸ dvd_add hit (dvd_mul_right modulus other)
    exact (Nat.dvd_add_iff_left (dvd_mul_right modulus root)).mpr both
  constructor
  · rcases le_total root other with lower | lower
    · simpa [min_eq_left lower] using hit
    · simpa [min_eq_right lower] using pair
  · intro value divides
    by_contra! small
    obtain ⟨belowRoot, belowOther⟩ := lt_min_iff.mp small
    obtain ⟨gap, rootEq⟩ := Nat.exists_eq_add_of_le belowRoot.le
    have product : modulus ∣ gap * (root + value + 1) := by
      have shape : value ^ 2 + value + 1 + gap * (root + value + 1) = root ^ 2 + root + 1 := by rw [rootEq]; ring
      exact (Nat.dvd_add_iff_right divides).mpr (shape ▸ hit)
    have shortGap : gap < modulus := by omega
    have shortSum : root + value + 1 < modulus := by omega
    by_cases first : prime ∣ gap
    · have second : ¬ prime ∣ root + value + 1 := by
        intro caught
        exact simple ((show gap + (root + value + 1) = 2 * root + 1 by omega) ▸ dvd_add first caught)
      have unit := ((Nat.Prime.coprime_iff_not_dvd hp).mpr second).pow_left exponent
      have final := Nat.le_of_dvd (by omega : 0 < gap) (unit.dvd_of_dvd_mul_right product)
      omega
    · have unit := ((Nat.Prime.coprime_iff_not_dvd hp).mpr first).pow_left exponent
      have final := Nat.le_of_dvd (by omega : 0 < root + value + 1) (unit.dvd_of_dvd_mul_left product)
      omega

private theorem polynomial_mod (root modulus : ℕ) :
    (root % modulus) ^ 2 + root % modulus + 1 ≡ root ^ 2 + root + 1 [MOD modulus] :=
  (((Nat.mod_modEq root modulus).pow 2).add (Nat.mod_modEq root modulus)).add Nat.ModEq.rfl

theorem only_six_primes {exponent value prime : ℕ} (large : 1 < exponent) (hp : prime.Prime)
    (divides : prime ^ exponent ∣ value ^ 2 + value + 1) (small : value < 7 ^ exponent) :
    prime ∈ [7, 13, 19, 31, 37, 43] := by
  have upper : value ^ 2 + value + 1 < (7 ^ exponent) ^ 2 := by
    rcases Nat.eq_zero_or_pos value with rfl | pos
    · have one : 1 < 7 ^ exponent := Nat.one_lt_pow (by omega) (by decide)
      simp only [zero_pow (by decide : 2 ≠ 0), Nat.zero_add]; nlinarith
    · calc
        value ^ 2 + value + 1 < (value + 1) ^ 2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_left small 2
  have powerLe := Nat.le_of_dvd (by positivity) divides
  have bound : prime < 49 := by
    by_contra! ge
    have le := Nat.pow_le_pow_left ge exponent
    rw [show (49 : ℕ) ^ exponent = (7 ^ exponent) ^ 2 by rw [show 49 = (7 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]] at le
    omega
  have pd : prime ∣ value ^ 2 + value + 1 := dvd_trans (dvd_pow_self _ (by omega)) divides
  have res := (polynomial_mod value prime).trans (Nat.modEq_zero_iff_dvd.mpr pd)
  have table : ∀ pp rem : Fin 49, pp.val.Prime → rem.val < pp.val → (rem.val ^ 2 + rem.val + 1) % pp.val = 0 →
      pp.val = 3 ∨ pp.val ∈ [7, 13, 19, 31, 37, 43] := by decide +kernel
  have split := table ⟨prime, bound⟩ ⟨value % prime, (Nat.mod_lt _ hp.pos).trans bound⟩ hp (Nat.mod_lt _ hp.pos)
    (by simpa [Nat.ModEq] using res)
  rcases split with eq | done
  · change prime = 3 at eq; subst prime
    have nine : 9 ∣ value ^ 2 + value + 1 := dvd_trans (show 3 ^ 2 ∣ 3 ^ exponent from Nat.pow_dvd_pow 3 large) divides
    have zero := (polynomial_mod value 9).trans (Nat.modEq_zero_iff_dvd.mpr nine)
    have noNine : ∀ rem : Fin 9, (rem.val ^ 2 + rem.val + 1) % 9 ≠ 0 := by decide
    exact (noNine ⟨value % 9, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.ModEq] using zero)).elim
  · exact done

theorem reduced_root_least {prime root exponent top : ℕ} (hp : prime.Prime) (pos : 0 < exponent)
    (le : exponent ≤ top) (hit : prime ^ top ∣ root ^ 2 + root + 1) (simple : ¬ prime ∣ 2 * root + 1) :
    let modulus := prime ^ exponent
    let reduced := root % modulus
    IsLeast {value : ℕ | modulus ∣ value ^ 2 + value + 1} (min reduced (modulus - 1 - reduced)) := by
  let modulus := prime ^ exponent
  have small : modulus ∣ prime ^ top := Nat.pow_dvd_pow _ le
  have lower := Nat.modEq_zero_iff_dvd.mp ((polynomial_mod root modulus).trans (Nat.modEq_zero_iff_dvd.mpr (small.trans hit)))
  have residue : root % modulus ≡ root [MOD prime] := (Nat.mod_modEq _ modulus).of_dvd (dvd_pow_self _ (by omega))
  apply symmetric_least hp (Nat.mod_lt _ (Nat.pow_pos hp.pos)) lower
  intro divides
  have derivative : 2 * (root % modulus) + 1 ≡ 2 * root + 1 [MOD prime] := (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  exact simple (Nat.modEq_zero_iff_dvd.mp (derivative.symm.trans (Nat.modEq_zero_iff_dvd.mpr divides)))

theorem checked_prefix (index prime : ℕ) (small : index < 128) (member : prime ∈ [7, 13, 19, 31, 37, 43]) :
    sInf {value : ℕ | 7 ^ (index + 1) ∣ value ^ 2 + value + 1} ≤
      sInf {value : ℕ | prime ^ (index + 1) ∣ value ^ 2 + value + 1} := by
  let reference : ℕ := 375726859392818892332570837275945807415730998385507779655193370130687656895632472130964590720029591993473549
  let data : List (ℕ × ℕ) := [(7, 375726859392818892332570837275945807415730998385507779655193370130687656895632472130964590720029591993473549), (13, 28711844194141536320770210715334834048245541738430068143701205386871226693505907216070898521770249113622633364191097851050892319888926603888325), (19, 14452918829259240691542083225162959572359135418129268887863545308555611565146401233164358179735786241209584832258809691046841497451501196269804539800093118614207856), (31, 4758910432542729647150724563660941332222116555915901256260279313840150745965860759516389056302148138278844863795028435854555785518306624970991636665836875577747601349540185235396819352203418), (37, 488650038931547042453618412505449029505587906274928178642942869215997420341813832035017943426022076269900554688282559266335646807146196830128037847420646014749599736541121558153157012561408170848244792), (43, 13611854123672298731679216474298989277358197953308860231308678672264884996386350240938164094585027561864384070422505685254859772670904410610853576705666041612136428337933552153215010698617292917865970568791641)]
  let sample := fun (base root degree : ℕ) =>
    let modulus := base ^ (degree + 1)
    min (root % modulus) (modulus - 1 - root % modulus)
  have entries : data.all (fun item => decide (item.1.Prime ∧ item.1 ^ 128 ∣ item.2 ^ 2 + item.2 + 1 ∧ ¬item.1 ∣ 2 * item.2 + 1)) = true := by
    dsimp only [data]; decide +kernel
  have comparisons : ∀ degree : Fin 128, data.all (fun item => decide (sample 7 reference degree.val ≤ sample item.1 item.2 degree.val)) = true := by
    dsimp only [data, reference, sample]; decide +kernel
  have identity (item : ℕ × ℕ) (included : item ∈ data) :
      sInf {value : ℕ | item.1 ^ (index + 1) ∣ value ^ 2 + value + 1} = sample item.1 item.2 index := by
    obtain ⟨hp, hit, simple⟩ := of_decide_eq_true ((List.all_eq_true.mp entries) item included)
    have least := reduced_root_least hp (Nat.succ_pos index) small hit simple
    exact (isLeast_csInf ⟨_, least.1⟩).unique least
  have initial : (7, reference) ∈ data := by dsimp only [reference, data]; decide
  have inMap : prime ∈ data.map Prod.fst := by simpa only [show data.map Prod.fst = [7, 13, 19, 31, 37, 43] by rfl] using member
  obtain ⟨item, included, rfl⟩ := List.mem_map.mp inMap
  calc
    _ = sample 7 reference index := identity (7, reference) initial
    _ ≤ sample item.1 item.2 index := of_decide_eq_true ((List.all_eq_true.mp (comparisons ⟨index, small⟩)) item included)
    _ = _ := (identity item included).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372457.main := by
  intro low high exponent value large least
  obtain ⟨index, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : exponent ≠ 0)
  obtain ⟨prime, hp, divides⟩ := least.1
  obtain ⟨root, bound, _, hit⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4) (by decide) (by decide) (by decide) (by decide) index
  let sevens : Set ℕ := {root | 7 ^ (index + 1) ∣ root ^ 2 + root + 1}
  have leastSeven := isLeast_csInf (s := sevens) ⟨root, hit⟩
  have upper : value ≤ sInf sevens := least.2 ⟨7, by decide, leastSeven.1⟩
  have below : value < 7 ^ (index + 1) := (upper.trans (leastSeven.2 hit)).trans_lt bound
  have member := only_six_primes large hp divides below
  have smallest := isLeast_csInf (s := {root : ℕ | prime ^ (index + 1) ∣ root ^ 2 + root + 1}) ⟨value, divides⟩
  have comp : sInf sevens ≤ sInf {root : ℕ | prime ^ (index + 1) ∣ root ^ 2 + root + 1} := by
    by_cases small : index < 128
    · exact checked_prefix index prime small member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact low _ _ (by omega) (by decide)
      · exact low _ _ (by omega) (by decide)
      · exact high _ _ (by omega) (by decide)
      · exact high _ _ (by omega) (by decide)
      · exact high _ _ (by omega) (by decide)
  exact (le_antisymm upper (comp.trans (smallest.2 divides))) ▸ leastSeven.1

theorem comparison_necessary (target : type_of% @OMA.S_oeis_a372457.main) {prime exponent : ℕ}
    (hp : prime.Prime) (large : 1 < exponent) (existsRoot : ∃ root : ℕ, prime ^ exponent ∣ root ^ 2 + root + 1) :
    sInf {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1} ≤ sInf {root : ℕ | prime ^ exponent ∣ root ^ 2 + root + 1} := by
  let candidates : Set ℕ := {value | ∃ divisor : ℕ, divisor.Prime ∧ divisor ^ exponent ∣ value ^ 2 + value + 1}
  let roots : Set ℕ := {root | prime ^ exponent ∣ root ^ 2 + root + 1}
  have selected := isLeast_csInf (s := roots) existsRoot
  have candidate : sInf roots ∈ candidates := ⟨prime, hp, selected.1⟩
  have smallest := isLeast_csInf (s := candidates) ⟨_, candidate⟩
  have seven := target exponent (sInf candidates) large smallest
  have first := isLeast_csInf (s := {root : ℕ | 7 ^ exponent ∣ root ^ 2 + root + 1}) ⟨_, seven⟩
  exact (first.2 seven).trans (smallest.2 candidate)

end OMA.R_oeis_a372457_R2
