import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1

/-! Finite classification of five repeated odd primes (H2).
Reuses the rational path-weight and odd-E character tail framework from sibling H1 (NoFiveBound). -/

namespace NoFiveClassify

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le
   one_add_le_B B_step B_anti prod_eq_two_mul one_add_pow_dvd_of_odd_mul three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)

private def smallDivs : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def smallDivs44 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199]

private def prime400Divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrime400 (p : ℕ) : Bool :=
  decide (7 ≤ p) && prime400Divs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem isPrime400_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : isPrime400 p = true := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h7, fun d hd => ?_⟩
  have hd1 : 1 < d := by
    simp only [prime400Divs, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  by_cases h : p = d
  · exact Or.inl h
  · right
    intro h0
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

private def isPrimeK (p : ℕ) : Bool :=
  decide (2 ≤ p) && (Nat.minFac p == p)

private theorem isPrimeK_of_prime {p : ℕ} (hp : p.Prime) : isPrimeK p = true := by
  simp only [isPrimeK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨hp.two_le, hp.minFac_eq⟩

private theorem list_contains_true {l : List ℕ} {a : ℕ} : l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x t ih =>
    change (match a == x with | true => true | false => t.contains a) = true ↔ a ∈ x :: t
    cases h : (a == x)
    · simp only [ih, List.mem_cons, beq_eq_false_iff_ne.mp h, false_or]
    · simp [beq_iff_eq.mp h]

private theorem list_contains_false {l : List ℕ} {a : ℕ} : l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, list_contains_true]

private def pseudoElig (forbP : List ℕ) (ban7 ban13 : Bool) (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
  !(forbP.contains p) &&
  (!ban7 || decide (p = 13 ∨ p % 7 ≠ 6)) &&
  (!ban13 || decide (p = 103 ∨ p % 13 ≠ 12)) &&
  smallDivs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem pseudoElig_of_prime {forbP : List ℕ} {ban7 ban13 : Bool} {p : ℕ}
    (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (hforb : p ∉ forbP)
    (hb7 : ban7 = true → p = 13 ∨ p % 7 ≠ 6)
    (hb13 : ban13 = true → p = 103 ∨ p % 13 ≠ 12) :
    pseudoElig forbP ban7 ban13 p = true := by
  simp only [pseudoElig, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, list_contains_false]
  refine ⟨⟨⟨⟨⟨h7, h6, h5⟩, hforb⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ban7 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb7 rfl)
  · cases ban13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb13 rfl)
  · intro d hd
    have hd1 : 1 < d := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases h : p = d
    · exact Or.inl h
    · right
      intro h0
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega

private def pseudoEligK (fixedBase forbP : List ℕ) (ban7 ban13 leaf61 ban11 : Bool) (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
  !(fixedBase.contains p) &&
  !(forbP.contains p) &&
  (!ban7 || decide (p = 13 ∨ p % 7 ≠ 6)) &&
  (!ban13 || decide (p = 103 ∨ p % 13 ≠ 12)) &&
  (!leaf61 || decide (p % 61 ≠ 60)) &&
  (!ban11 || decide (p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0)) &&
  smallDivs44.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem pseudoEligK_of_prime {fixedBase forbP : List ℕ} {ban7 ban13 leaf61 ban11 : Bool} {p : ℕ}
    (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (hfix : p ∉ fixedBase) (hforb : p ∉ forbP)
    (hb7 : ban7 = true → p = 13 ∨ p % 7 ≠ 6)
    (hb13 : ban13 = true → p = 103 ∨ p % 13 ≠ 12)
    (hl61 : leaf61 = true → ¬ 61 ∣ p + 1)
    (hb11 : ban11 = true → p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0) :
    pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true := by
  simp only [pseudoEligK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, list_contains_false]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h7, h6, h5⟩, hfix⟩, hforb⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ban7 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb7 rfl)
  · cases ban13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb13 rfl)
  · cases leaf61 with
    | false => exact Or.inl rfl
    | true => right; intro h; apply hl61 rfl; exact Nat.dvd_of_mod_eq_zero (by omega)
  · cases ban11 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb11 rfl)
  · intro d hd
    have hd1 : 1 < d := by
      simp only [smallDivs44, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases h : p = d
    · exact Or.inl h
    · right
      intro h0
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega

private def eMin (e11 e19 : Bool) (r : ℕ) : ℕ :=
  if e11 && r == 11 then 4
  else if e19 && r == 19 then 4
  else if r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 4
  else if r % 3 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 3
  else 2

private def eMinK (e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool) (r : ℕ) : ℕ :=
  if r == 11 then (if e11_6 then 6 else if e11_4 then 4 else 2)
  else if r == 17 then (if e17_8 then 8 else 4)
  else if r == 19 then (if e19_8 then 8 else if e19_4 then 4 else 2)
  else if r == 79 then (if e79_4 then 4 else 2)
  else if r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 4
  else if r % 3 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 3
  else 2

private def cM (M : ℕ) : ℚ := if M % 3 = 1 then 4 / 3 else 2 / 3
private def chi (M : ℕ) : ℚ := if M % 3 = 1 then 1 else -1

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if r ≤ 1 then m else if m % r = 0 then stripFactor r k (m / r) else m

private def isSmooth (fixed : List ℕ) (M : ℕ) : Bool :=
  decide (0 < M) && (fixed.foldl (fun m r => stripFactor r 8 m) M == 1)

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictAsc (b :: t)

private def prodMGen (pelig : ℕ → Bool) (w : ℕ → ℚ) (fixed forbL : List ℕ)
    (ibFn : ℕ → ℕ) (M : ℕ) : ℚ :=
  ((List.range (ibFn M)).map fun i =>
    let p := 2 ^ (i + 1) * M - 1
    if !(fixed.contains p) && !(forbL.contains p) && pelig p then w p else 1).prod

private def checkLeafGen (pelig : ℕ → Bool) (w : ℕ → ℚ) (forbL : List ℕ)
    (eFn : ℕ → ℕ) (ibFn : ℕ → ℕ) (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  decide (7 ≤ lo ∧ fixed.length ≤ 5) &&
  isStrictAsc em &&
  em.all (isSmooth fixed) &&
  em.all (fun M => decide (ibFn M % 2 = 0)) &&
  let kL := 5 - fixed.length
  let base : ℚ := (4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
    (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eFn r).prod *
    (1 + 1 / (lo : ℚ) ^ 2) ^ kL
  let pr : ℚ := (em.map (prodMGen pelig w fixed forbL ibFn)).prod
  let tIn : ℚ := (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (ibFn M) * (M : ℚ))).sum
  let sumEm : ℚ := (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum
  let sp : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod
  let sm : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod
  let tailM : ℚ := (sp + (1 / 3 : ℚ) * sm) * ((lo : ℚ) / ((lo : ℚ) - 1)) ^ kL - sumEm
  let tail : ℚ := tailM + tIn
  decide (tail < 1 ∧ base * pr < 2 * (1 - tail))

private def checkLeaf (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL : List ℕ) (e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  checkLeafGen (pseudoElig forbP ban7 ban13) w forbL (eMin e11 e19) (fun M => if M == 1 then 16 else 10) fixed lo em

private inductive CaseTree where
  | L (em : List ℕ) : CaseTree
  | S111719 : CaseTree
  | T : CaseTree
  | B (p : ℕ) (withP : CaseTree) (geNext : CaseTree) : CaseTree

private def checkTree (stopAllowed allowT : Bool) (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL skip : List ℕ) (e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) : CaseTree → Bool
  | .L em => checkLeaf forbP ban7 ban13 w forbL e11 e19 fixed lo em
  | .S111719 => stopAllowed && fixed.contains 11 && fixed.contains 17 && fixed.contains 19
  | .T => allowT && (fixed == [79, 41, 19, 17, 11] || fixed == [79, 53, 19, 17, 11])
  | .B p withP geNext =>
    decide (lo ≤ p ∧ p < 400) &&
    ((List.range p).all fun q =>
      if q < lo ∨ !isPrime400 q then true
      else fixed.contains q || skip.contains q) &&
    checkTree stopAllowed allowT forbP ban7 ban13 w forbL skip e11 e19 (p :: fixed) (p + 1) withP &&
    checkTree stopAllowed allowT forbP ban7 ban13 w forbL skip e11 e19 fixed (p + 1) geNext

private def checkTable (forbP : List ℕ) (ban7 ban13 leaf61 : Bool) (Pmax : ℕ)
    (keys : List ℕ) (w : ℕ → ℚ) : Bool :=
  keys.all fun c =>
    if leaf61 && c == 61 then
      decide (1 + 1 / (61 : ℚ) ≤ w 61 ∧ w 61 ≤ (62 : ℚ) / 60)
    else
      decide (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
              (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c) &&
      (List.range (Pmax / (6 * c) + 2)).all fun t =>
        let u := 6 * t + 2
        let p := u * c - 1
        if u % c = 0 ∨ Pmax < p ∨ !pseudoElig forbP ban7 ban13 p then true
        else decide ((1 + 1 / (c : ℚ)) * w p ≤ w c)

private def validU (fixedBase forbP : List ℕ) (kL lo c : ℕ) (ban7 ban13 leaf61 : Bool) :
    ℕ → ℕ → Bool
  | 0, m => m == 1
  | fuel + 1, m =>
    if m ≤ 1 then m == 1
    else
      let q := m.minFac
      let qok : Bool :=
        (q == 2) ||
        fixedBase.contains q ||
        (decide (0 < kL ∧ lo ≤ q ∧ 7 ≤ q ∧ q ≠ 13) && (!ban13 || decide (q ≠ 103))) ||
        (decide (c < q ∧ q % 6 = 1 ∧ q % 5 ≠ 4) &&
          !(forbP.contains q) &&
          (!ban7 || decide (q ≠ 7 ∧ (q = 13 ∨ q % 7 ≠ 6))) &&
          (!ban13 || decide (q ≠ 13 ∧ (q = 103 ∨ q % 13 ≠ 12))) &&
          (!leaf61 || decide (q ≠ 61)) &&
          decide (m % (q * q) ≠ 0))
      qok && validU fixedBase forbP kL lo c ban7 ban13 leaf61 fuel (m / q)

private inductive WTree where
  | E : WTree
  | N (c pmax : ℕ) (w : ℚ) (l r : WTree) : WTree

private def WTree.lookup (p : ℕ) : WTree → ℚ
  | .E => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  | .N c _ v l r =>
    if p < c then l.lookup p
    else if c < p then r.lookup p
    else v

private def WTree.allNode (P : ℕ → ℕ → ℚ → Prop) : WTree → Prop
  | .E => True
  | .N c pm w l r => P c pm w ∧ l.allNode P ∧ r.allNode P

private theorem WTree_lookup_spec {P : ℕ → ℕ → ℚ → Prop} :
    ∀ (t : WTree), t.allNode P → ∀ c : ℕ,
      t.lookup c = ((c : ℚ) + 1) / ((c : ℚ) - 1) ∨ ∃ pm, P c pm (t.lookup c)
  | .E, _, c => Or.inl rfl
  | .N k pm w l r, h, c => by
    rcases h with ⟨hn, hl, hr⟩
    by_cases hlt : c < k
    · simpa [WTree.lookup, hlt] using WTree_lookup_spec l hl c
    · by_cases hgt : k < c
      · simpa [WTree.lookup, hlt, hgt] using WTree_lookup_spec r hr c
      · have hck : c = k := by omega
        subst hck
        right
        exact ⟨pm, by simpa [WTree.lookup, hlt, hgt] using hn⟩

private def checkNodeK (fixedBase forbP : List ℕ) (kL lo : ℕ)
    (ban7 ban13 leaf61 ban11 : Bool) (root : WTree) (c pmax : ℕ) (wc : ℚ) : Bool :=
  if leaf61 && c == 61 then
    decide (1 + 1 / (61 : ℚ) ≤ wc ∧ wc ≤ (62 : ℚ) / 60)
  else if ban7 && c == 7 then
    decide (1 + 1 / (7 : ℚ) ≤ wc ∧ wc ≤ (8 : ℚ) / 6 ∧
      (1 + 1 / (7 : ℚ)) * root.lookup 13 ≤ wc)
  else if ban13 && c == 13 then
    decide (1 + 1 / (13 : ℚ) ≤ wc ∧ wc ≤ (14 : ℚ) / 12 ∧
      (1 + 1 / (13 : ℚ)) * root.lookup 103 ≤ wc)
  else
    decide (7 ≤ pmax ∧ pmax ≤ 10000000 ∧
      1 + 1 / (c : ℚ) ≤ wc ∧ wc ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
      (1 + 1 / (c : ℚ)) * (((pmax : ℚ) + 2) / (pmax : ℚ)) ≤ wc) &&
    (List.range (pmax / (6 * c) + 2)).all fun t =>
      let u := 6 * t + 2
      let p := u * c - 1
      if u % c = 0 ∨ pmax < p ∨ !pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p ∨
         !isPrimeK p ∨ !validU fixedBase forbP kL lo c ban7 ban13 leaf61 26 u then true
      else decide ((1 + 1 / (c : ℚ)) * root.lookup p ≤ wc)

private def checkWTreeK (fixedBase forbP : List ℕ) (kL lo : ℕ)
    (ban7 ban13 leaf61 ban11 : Bool) (root : WTree) : WTree → Bool
  | .E => true
  | .N c pmax wc l r =>
    checkNodeK fixedBase forbP kL lo ban7 ban13 leaf61 ban11 root c pmax wc &&
    checkWTreeK fixedBase forbP kL lo ban7 ban13 leaf61 ban11 root l &&
    checkWTreeK fixedBase forbP kL lo ban7 ban13 leaf61 ban11 root r

private theorem checkWTreeK_allNode {fixedBase forbP : List ℕ} {kL lo : ℕ}
    {ban7 ban13 leaf61 ban11 : Bool} {root : WTree} :
    ∀ t : WTree, checkWTreeK fixedBase forbP kL lo ban7 ban13 leaf61 ban11 root t = true →
      t.allNode (fun c pm wc => checkNodeK fixedBase forbP kL lo ban7 ban13 leaf61 ban11 root c pm wc = true)
  | .E, _ => trivial
  | .N c pm wc l r, h => by
    simp only [checkWTreeK, Bool.and_eq_true] at h
    exact ⟨h.1.1, checkWTreeK_allNode l h.1.2, checkWTreeK_allNode r h.2⟩

private inductive CaseTreeK where
  | L (ibDef : ℕ) (em : List ℕ) : CaseTreeK
  | T : CaseTreeK
  | H (a b : ℕ) : CaseTreeK
  | B (p : ℕ) (withP : CaseTreeK) (geNext : CaseTreeK) : CaseTreeK

private def checkTreeK (allowT allowH : Bool) (fixedBase forbP : List ℕ)
    (ban7 ban13 leaf61 ban11 : Bool) (w : ℕ → ℚ) (forbL skip : List ℕ)
    (e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool) (fixed : List ℕ) (lo : ℕ) : CaseTreeK → Bool
  | .L ibDef em =>
    checkLeafGen (pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11) w forbL
      (eMinK e11_4 e11_6 e17_8 e19_4 e19_8 e79_4)
      (fun M => if M == 1 then 16 else ibDef) fixed lo em
  | .T => allowT && (fixed == [79, 41, 11, 17, 19] || fixed == [79, 53, 11, 17, 19])
  | .H a b => allowH && (fixed == [b, a, 11, 17, 19]) &&
      ((a == 29 && b == 79) || (a == 41 && b == 53) || (a == 79 && b == 97) ||
       (a == 79 && b == 83) || (a == 23 && b == 79))
  | .B p withP geNext =>
    decide (lo ≤ p ∧ p < 400) &&
    ((List.range p).all fun q =>
      if q < lo ∨ !isPrime400 q then true
      else fixed.contains q || skip.contains q) &&
    checkTreeK allowT allowH fixedBase forbP ban7 ban13 leaf61 ban11 w forbL skip
      e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 (p :: fixed) (p + 1) withP &&
    checkTreeK allowT allowH fixedBase forbP ban7 ban13 leaf61 ban11 w forbL skip
      e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 fixed (p + 1) geNext

private def lookupIb : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, ib) :: t, M => if m == M then ib else lookupIb t M

private def checkLeaf5 (fixedBase forbP : List ℕ) (ban7 ban13 leaf61 ban11 : Bool)
    (w : ℕ → ℚ) (forbL : List ℕ) (e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool)
    (S_list : List ℕ) (emPairs : List (ℕ × ℕ)) : Bool :=
  checkLeafGen
    (fun p => pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p && isPrimeK p)
    w forbL (eMinK e11_4 e11_6 e17_8 e19_4 e19_8 e79_4)
    (lookupIb emPairs) S_list 1000 (emPairs.map Prod.fst)


private theorem eMinK_eq_eMin (e11 e19 : Bool) (r : ℕ) :
    eMinK e11 false false e19 false false r = eMin e11 e19 r := by
  dsimp only [eMin, eMinK]
  by_cases h11 : r = 11
  · subst r; cases e11 <;> cases e19 <;> decide
  · by_cases h17 : r = 17
    · subst r; cases e11 <;> cases e19 <;> decide
    · by_cases h19 : r = 19
      · subst r; cases e11 <;> cases e19 <;> decide
      · by_cases h79 : r = 79
        · subst r; cases e11 <;> cases e19 <;> decide
        · simp [h11, h17, h19, h79]


private def keys_1 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193]

private def w_1 (p : ℕ) : ℚ :=
  match p with
  | 7 => 4983 / 4000
  | 13 => 109003 / 100000
  | 31 => 102058 / 96875
  | 37 => 1929811 / 1850000
  | 43 => 102667 / 100000
  | 61 => 51029 / 50000
  | 67 => 119 / 117
  | 73 => 101569 / 100000
  | 97 => 101687 / 100000
  | 103 => 101217 / 100000
  | 127 => 100901 / 100000
  | 151 => 50379 / 50000
  | 157 => 79 / 78
  | 163 => 656 / 651
  | 181 => 25173 / 25000
  | 193 => 100649 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_1_default (p : ℕ) (h : p ∉ keys_1) : w_1 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_1
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_1 : checkTable [] false false false 3000 keys_1 w_1 = true := by
  decide +kernel

private def keys_2 : List ℕ := [7, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193]

private def w_2 (p : ℕ) : ℚ :=
  match p with
  | 7 => 128 / 111
  | 31 => 102058 / 96875
  | 37 => 1929811 / 1850000
  | 43 => 102667 / 100000
  | 61 => 51029 / 50000
  | 67 => 119 / 117
  | 73 => 101569 / 100000
  | 97 => 101687 / 100000
  | 103 => 101217 / 100000
  | 127 => 100901 / 100000
  | 151 => 50379 / 50000
  | 157 => 79 / 78
  | 163 => 656 / 651
  | 181 => 25173 / 25000
  | 193 => 100649 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_2_default (p : ℕ) (h : p ∉ keys_2) : w_2 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_2
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_2 : checkTable [13] false false false 3000 keys_2 w_2 = true := by
  decide +kernel

private def keys_b : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277]

private def w_b (p : ℕ) : ℚ :=
  match p with
  | 7 => 3111 / 2500
  | 13 => 21777 / 20000
  | 31 => 26287 / 25000
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 50931 / 50000
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 103 => 260351 / 257500
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 7929467 / 7850000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 100373 / 100000
  | 331 => 166 / 165
  | 367 => 100423 / 100000
  | 373 => 100289 / 100000
  | 397 => 2587 / 2580
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 25043 / 25000
  | 733 => 2003 / 2000
  | 823 => 20027 / 20000
  | 967 => 484 / 483
  | 1087 => 2040272 / 2038125
  | 1291 => 100091 / 100000
  | 1471 => 2760368 / 2758125
  | 2143 => 4020536 / 4018125
  | 2503 => 4695626 / 4693125
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_b_default (p : ℕ) (h : p ∉ keys_b) : w_b p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_b
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b : checkTable [] true false false 15000 keys_b w_b = true := by
  decide +kernel

private def keys_b_no61 : List ℕ := [7, 13, 31, 37, 43, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277]

private def w_b_no61 (p : ℕ) : ℚ :=
  match p with
  | 7 => 3111 / 2500
  | 13 => 21777 / 20000
  | 31 => 512 / 495
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 103 => 260351 / 257500
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 7929467 / 7850000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 100373 / 100000
  | 331 => 166 / 165
  | 367 => 100423 / 100000
  | 373 => 100289 / 100000
  | 397 => 2587 / 2580
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 25043 / 25000
  | 733 => 2003 / 2000
  | 823 => 20027 / 20000
  | 967 => 484 / 483
  | 1087 => 2040272 / 2038125
  | 1291 => 100091 / 100000
  | 1471 => 2760368 / 2758125
  | 2143 => 4020536 / 4018125
  | 2503 => 4695626 / 4693125
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_b_no61_default (p : ℕ) (h : p ∉ keys_b_no61) : w_b_no61 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_b_no61
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b_no61 : checkTable [61] true false false 15000 keys_b_no61 w_b_no61 = true := by
  decide +kernel

private def keys_b_61 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277]

private def w_b_61 (p : ℕ) : ℚ :=
  match p with
  | 7 => 3111 / 2500
  | 13 => 21777 / 20000
  | 31 => 64 / 61
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 62 / 61
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 103 => 260351 / 257500
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 7929467 / 7850000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 100373 / 100000
  | 331 => 166 / 165
  | 367 => 100423 / 100000
  | 373 => 100289 / 100000
  | 397 => 2587 / 2580
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 25043 / 25000
  | 733 => 2003 / 2000
  | 823 => 20027 / 20000
  | 967 => 484 / 483
  | 1087 => 2040272 / 2038125
  | 1291 => 100091 / 100000
  | 1471 => 2760368 / 2758125
  | 2143 => 4020536 / 4018125
  | 2503 => 4695626 / 4693125
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_b_61_default (p : ℕ) (h : p ∉ keys_b_61) : w_b_61 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_b_61
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_b_61 : checkTable [] true false true 15000 keys_b_61 w_b_61 = true := by
  decide +kernel

private def keys_3 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 127, 151, 157, 163, 193, 211, 241, 271, 313, 367, 373, 421, 487, 541, 577, 631]

private def w_3 (p : ℕ) : ℚ :=
  match p with
  | 7 => 123509 / 100000
  | 13 => 308 / 285
  | 31 => 26287 / 25000
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 50931 / 50000
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 19829 / 19625
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 313 => 251 / 250
  | 367 => 184 / 183
  | 373 => 100289 / 100000
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 631 => 25043 / 25000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_3_default (p : ℕ) (h : p ∉ keys_3) : w_3 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_3
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_3 : checkTable [103] true false false 15000 keys_3 w_3 = true := by
  decide +kernel

private def keys_3_61 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 127, 151, 157, 163, 193, 211, 241, 271, 313, 367, 373, 421, 487, 541, 577, 631]

private def w_3_61 (p : ℕ) : ℚ :=
  match p with
  | 7 => 123509 / 100000
  | 13 => 308 / 285
  | 31 => 64 / 61
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 62 / 61
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 19829 / 19625
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 313 => 251 / 250
  | 367 => 184 / 183
  | 373 => 100289 / 100000
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 631 => 25043 / 25000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_3_61_default (p : ℕ) (h : p ∉ keys_3_61) : w_3_61 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_3_61
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_3_61 : checkTable [103] true false true 15000 keys_3_61 w_3_61 = true := by
  decide +kernel

private def keys_4 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277, 7873]

private def w_4 (p : ℕ) : ℚ :=
  match p with
  | 7 => 80104 / 64375
  | 13 => 70091 / 64375
  | 31 => 105147 / 100000
  | 37 => 104143 / 100000
  | 43 => 10239 / 10000
  | 61 => 7936 / 7791
  | 67 => 340187 / 335000
  | 73 => 1591 / 1569
  | 103 => 130169 / 128750
  | 127 => 100809 / 100000
  | 151 => 3147 / 3125
  | 157 => 792923 / 785000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 9328 / 9261
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 10037 / 10000
  | 331 => 166 / 165
  | 367 => 2300184 / 2290625
  | 373 => 3553 / 3543
  | 397 => 25067 / 25000
  | 421 => 9284 / 9261
  | 487 => 7808 / 7791
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 100167 / 100000
  | 733 => 4587867 / 4581250
  | 823 => 10013 / 10000
  | 967 => 484 / 483
  | 1087 => 3400272 / 3396875
  | 1291 => 4037823 / 4034375
  | 1471 => 25019 / 25000
  | 2143 => 20011 / 20000
  | 2503 => 2001 / 2000
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | 7873 => 100021 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_4_default (p : ℕ) (h : p ∉ keys_4) : w_4 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_4
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_4 : checkTable [] true true false 25000 keys_4 w_4 = true := by
  decide +kernel

private def keys_4_61 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277, 7873]

private def w_4_61 (p : ℕ) : ℚ :=
  match p with
  | 7 => 80104 / 64375
  | 13 => 70091 / 64375
  | 31 => 64 / 61
  | 37 => 104143 / 100000
  | 43 => 10239 / 10000
  | 61 => 62 / 61
  | 67 => 340187 / 335000
  | 73 => 1591 / 1569
  | 103 => 130169 / 128750
  | 127 => 100809 / 100000
  | 151 => 3147 / 3125
  | 157 => 792923 / 785000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 9328 / 9261
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 10037 / 10000
  | 331 => 166 / 165
  | 367 => 2300184 / 2290625
  | 373 => 3553 / 3543
  | 397 => 25067 / 25000
  | 421 => 9284 / 9261
  | 487 => 7808 / 7791
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 100167 / 100000
  | 733 => 4587867 / 4581250
  | 823 => 10013 / 10000
  | 967 => 484 / 483
  | 1087 => 3400272 / 3396875
  | 1291 => 4037823 / 4034375
  | 1471 => 25019 / 25000
  | 2143 => 20011 / 20000
  | 2503 => 2001 / 2000
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | 7873 => 100021 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem w_4_61_default (p : ℕ) (h : p ∉ keys_4_61) : w_4_61 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_4_61
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ok_tab_4_61 : checkTable [] true true true 25000 keys_4_61 w_4_61 = true := by
  decide +kernel



-- Section 3: Smoothness, odd-E geometric character sum, and tail bounds.

private theorem nodup_of_isStrictAsc : ∀ l : List ℕ, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := nodup_of_isStrictAsc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) iht
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons iht hxt)

private theorem stripFactor_spec {r : ℕ} (hr : r.Prime) : ∀ (k m : ℕ),
    ∀ q : ℕ, q.Prime → q ∣ m → q ≠ r → q ∣ stripFactor r k m
  | 0, m, q, _, hqm, _ => hqm
  | k + 1, m, q, hqp, hqm, hqr => by
    simp only [stripFactor]
    have hnot1 : ¬ r ≤ 1 := by have := hr.two_le; omega
    rw [if_neg hnot1]
    split_ifs with hdiv
    · apply stripFactor_spec hr k (m / r) q hqp _ hqr
      have hrd : r ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hmul : m = r * (m / r) := (Nat.mul_div_cancel' hrd).symm
      rw [hmul] at hqm
      rcases hqp.dvd_mul.mp hqm with hqr' | hqdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hr).mp hqr') hqr
      · exact hqdiv
    · exact hqm

private theorem primeFactors_of_isSmooth {fixed : List ℕ} (hf : ∀ r ∈ fixed, r.Prime) {M : ℕ}
    (hs : isSmooth fixed M = true) : 0 < M ∧ M.primeFactors ⊆ fixed.toFinset := by
  simp only [isSmooth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  refine ⟨hs.1, fun q hq => ?_⟩
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hnot
  have hnotl : q ∉ fixed := by simpa [List.mem_toFinset] using hnot
  have hfold : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, r.Prime) → q ∉ l → q ∣ m →
      q ∣ l.foldl (fun x r => stripFactor r 8 x) m := by
    intro l
    induction l with
    | nil => intro m _ _ hd; exact hd
    | cons r t ih =>
      intro m hpr hqnt hd
      simp only [List.foldl_cons]
      have hqr : q ≠ r := fun h => hqnt (h ▸ List.mem_cons_self ..)
      have hqt : q ∉ t := fun h => hqnt (List.mem_cons_of_mem _ h)
      exact ih _ (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hqt
        (stripFactor_spec (hpr r (List.mem_cons_self ..)) 8 m q hqp hd hqr)
  have hd1 := hfold fixed M hf hnotl hqd
  rw [hs.2] at hd1
  exact hqp.not_dvd_one hd1

private theorem geom_sum_odd_pos (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), x ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), x ^ k ≤ 1 / (1 - x) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg hx0 k, ?_⟩
  have hgs := geom_sum_mul x (2 * m + 2)
  have hpos : 0 < 1 - x := by linarith
  have hpow : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  rw [le_div_iff₀ hpos]
  nlinarith

private theorem geom_sum_odd_neg (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ≤ 1 / (1 + x) := by
  have hgs := geom_sum_mul (-x) (2 * m + 2)
  have heven : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  rw [heven] at hgs
  have hpos : 0 < 1 + x := by linarith
  have hpow0 : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  have hpow1 : x ^ (2 * m + 2) ≤ 1 := pow_le_one₀ hx0 hx1
  constructor
  · nlinarith
  · rw [le_div_iff₀ hpos]
    nlinarith

private theorem geom_sum_quarter (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) →
      ∑ i ∈ s, (1 / 4 : ℚ) ^ i ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ a := by
  induction n with
  | zero =>
    intro s a hc _
    rw [Finset.card_eq_zero.mp hc]
    simp only [Finset.sum_empty]
    positivity
  | succ n ih =>
    intro s a hc ha
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hm := s.min'_mem hne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, hc]; rfl) (by
      intro i hi
      have hl := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne' := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    have hpow : (1 / 4 : ℚ) ^ m ≤ (1 / 4 : ℚ) ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) ham
    have hsucc : (1 / 4 : ℚ) ^ (m + 1) = (1 / 4 : ℚ) ^ m * (1 / 4 : ℚ) := pow_succ _ _
    linarith

private theorem sum_parity_tail {M ib : ℕ} (hM : 0 < M) (hM3 : M % 3 ≠ 0) (hib : ib % 2 = 0)
    (I : Finset ℕ) (hI : ∀ i ∈ I, ib ≤ i ∧ (2 ^ (i + 1) * M) % 3 = 2) :
    ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) ≤ cM M / ((2 : ℚ) ^ ib * (M : ℚ)) := by
  classical
  have hMpos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  obtain ⟨h, rfl⟩ : ∃ h, ib = 2 * h := ⟨ib / 2, by omega⟩
  have h2pow : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
  rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
  · -- Only even i = 2*k work
    have heven : ∀ i ∈ I, i % 2 = 0 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hodd
      have hi1 : i = 2 * (i / 2) + 1 := by omega
      rw [hi1, show 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) by ring, Nat.mul_mod, h2pow, h1] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (M : ℚ)) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ex := heven x hx
        have ey := heven y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ex := heven i hi
      have hi2 : i = 2 * (i / 2) := by omega
      nth_rw 1 [hi2]
      rw [pow_succ, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (M : ℚ))
    refine hstep.trans (le_of_eq ?_)
    simp only [cM, h1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
  · -- Only odd i = 2*k + 1 work
    have hodd : ∀ i ∈ I, i % 2 = 1 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hev
      have hi2 : i = 2 * (i / 2) := by omega
      rw [hi2, pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * (i / 2))), h2pow, h2] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (2 * (M : ℚ))) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ox := hodd x hx
        have oy := hodd y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ox := hodd i hi
      have hi2 : i = 2 * (i / 2) + 1 := by omega
      nth_rw 1 [hi2]
      rw [show 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 by ring, pow_add, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
      ring
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (2 * (M : ℚ)))
    refine hstep.trans (le_of_eq ?_)
    have hne1 : M % 3 ≠ 1 := by omega
    simp only [cM, hne1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
    ring

private def smoothBox (E : ℕ) : List ℕ → Finset ℕ
  | [] => {1}
  | r :: l => ((Finset.range (E + 1)) ×ˢ smoothBox E l).image (fun p => r ^ p.1 * p.2)

private theorem smoothBox_props (E : ℕ) : ∀ (l : List ℕ), (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M ∈ smoothBox E l, 0 < M ∧ M.primeFactors ⊆ l.toFinset ∧ M % 3 ≠ 0
  | [], _, M, hM => by
    rw [smoothBox, Finset.mem_singleton] at hM
    subst hM
    exact ⟨by decide, by simp, by decide⟩
  | r :: l, hl, M, hM => by
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hM
    obtain ⟨⟨k, m⟩, ⟨_, hm⟩, rfl⟩ := hM
    have hr := hl r (List.mem_cons_self ..)
    have ih := smoothBox_props E l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
    have hpos : 0 < r ^ k * m := Nat.mul_pos (pow_pos hr.1.pos k) ih.1
    refine ⟨hpos, fun q hq => ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqd with hqr | hqm
      · have heq := (Nat.prime_dvd_prime_iff_eq hqp hr.1).mp (hqp.dvd_of_dvd_pow hqr)
        simp [heq]
      · have hmem := ih.2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqm, ih.1.ne'⟩)
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr hmem
    · intro h0
      have h3d := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp h3d with h3r | h3m
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.prime_three.dvd_of_dvd_pow h3r)
        omega
      · exact ih.2.2 (Nat.mod_eq_zero_of_dvd h3m)

private theorem mem_smoothBox (E : ℕ) : ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M : ℕ, 0 < M → M.primeFactors ⊆ l.toFinset → (∀ r ∈ l, M.factorization r ≤ E) →
      M ∈ smoothBox E l
  | [], _, _, M, hpos, hsub, _ => by
    simp only [List.toFinset_nil, Finset.subset_empty] at hsub
    have hM1 : M = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hpos.ne'
      rw [hsub, Finset.prod_empty] at this
      exact this
    simp [smoothBox, hM1]
  | r :: l, hnd, hl, M, hpos, hsub, hexp => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    let k := M.factorization r
    let m := ordCompl[r] M
    have hfac : r ^ k * m = M := Nat.ordProj_mul_ordCompl_eq_self M r
    have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hfac; omega)
    have hndvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr.1 hpos.ne'
    have hmdvd : m ∣ M := ⟨r ^ k, by rw [mul_comm, hfac]⟩
    have hmsub : m.primeFactors ⊆ l.toFinset := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hmdvd, hpos.ne'⟩
      have hqr : q ≠ r := fun he => hndvd (he ▸ hqd)
      have hmem := hsub hqM
      simp only [List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hqr
    have hmexp : ∀ x ∈ l, m.factorization x ≤ E := by
      intro x hx
      have hle : m.factorization x ≤ M.factorization x :=
        (Nat.factorization_le_iff_dvd hmpos.ne' hpos.ne').mpr hmdvd x
      exact hle.trans (hexp x (List.mem_cons_of_mem _ hx))
    have hm_in := mem_smoothBox E l hndl (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hmpos hmsub hmexp
    have hk_lt : k < E + 1 := Nat.lt_succ_of_le (hexp r (List.mem_cons_self ..))
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(k, m), ⟨hk_lt, hm_in⟩, hfac⟩

private theorem sum_smoothBox_mult (E : ℕ) (f : ℕ → ℚ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, 0 < a → 0 < b → a % 3 ≠ 0 → b % 3 ≠ 0 → f (a * b) = f a * f b) :
    ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
      ∑ M ∈ smoothBox E l, f M =
        (l.map fun r => ∑ k ∈ Finset.range (E + 1), (f r) ^ k).prod
  | [], _, _ => by simp [smoothBox, hf1]
  | r :: l, hnd, hl => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x.Prime ∧ 7 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hnotdvd : ∀ m ∈ smoothBox E l, ¬ r ∣ m := by
      intro m hm hd
      have hm_p := smoothBox_props E l hl' m hm
      have hmem := hm_p.2.1 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hm_p.1.ne'⟩)
      exact hrnl (List.mem_toFinset.mp hmem)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => r ^ p.1 * p.2)
        (((Finset.range (E + 1)) ×ˢ smoothBox E l : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      have hm1 := smoothBox_props E l hl' m1 h1.2
      have hm2 := smoothBox_props E l hl' m2 h2.2
      have hnd1 := hnotdvd m1 h1.2
      have hnd2 := hnotdvd m2 h2.2
      have hv1 : (r ^ k1 * m1).factorization r = k1 := by
        rw [Nat.factorization_mul (pow_ne_zero k1 hr.1.ne_zero) hm1.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hv2 : (r ^ k2 * m2).factorization r = k2 := by
        rw [Nat.factorization_mul (pow_ne_zero k2 hr.1.ne_zero) hm2.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      dsimp only at heq
      have hk : k1 = k2 := by rw [← hv1, heq, hv2]
      subst hk
      have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.1.pos k1) heq
      exact Prod.ext rfl hm
    have hpowf : ∀ k : ℕ, f (r ^ k) = (f r) ^ k := by
      intro k
      induction k with
      | zero => simp [hf1]
      | succ k ih =>
        have hrk3 : r ^ k % 3 ≠ 0 := by
          intro h0
          exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
        rw [pow_succ, hfmul (r ^ k) r (pow_pos hr.1.pos k) hr.1.pos hrk3 hr3, ih, pow_succ]
    simp only [smoothBox, List.map_cons, List.prod_cons]
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ k ∈ Finset.range (E + 1),
        ∑ m ∈ smoothBox E l, f (r ^ k * m) = (f r) ^ k * ∑ m ∈ smoothBox E l, f m := by
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_p := smoothBox_props E l hl' m hm
      have hrk3 : r ^ k % 3 ≠ 0 := by
        intro h0
        exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
      rw [hfmul (r ^ k) m (pow_pos hr.1.pos k) hm_p.1 hrk3 hm_p.2.2, hpowf k]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_smoothBox_mult E f hf1 hfmul l hndl hl']

private theorem smooth_char_bound (l : List ℕ) (hnd : l.Nodup) (hl : ∀ r ∈ l, r.Prime ∧ 7 ≤ r)
    (F : Finset ℕ) (hF : ∀ M ∈ F, 0 < M ∧ M.primeFactors ⊆ l.toFinset) :
    ∑ M ∈ F, cM M / (M : ℚ) ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
  classical
  let K := F.sup fun M => l.toFinset.sup fun r => M.factorization r
  let E := 2 * K + 1
  have hsub : F ⊆ smoothBox E l := by
    intro M hM
    refine mem_smoothBox E l hnd hl M (hF M hM).1 (hF M hM).2 (fun r hr => ?_)
    have h1 : M.factorization r ≤ l.toFinset.sup fun x => M.factorization x :=
      Finset.le_sup (f := fun x => M.factorization x) (List.mem_toFinset.mpr hr)
    have h2 : (l.toFinset.sup fun x => M.factorization x) ≤ K :=
      Finset.le_sup (f := fun M => l.toFinset.sup fun x => M.factorization x) hM
    omega
  have hle_box : ∑ M ∈ F, cM M / (M : ℚ) ≤ ∑ M ∈ smoothBox E l, cM M / (M : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro M _ _
    dsimp only [cM]
    split_ifs <;> positivity
  have hsplit : ∑ M ∈ smoothBox E l, cM M / (M : ℚ) =
      (∑ M ∈ smoothBox E l, 1 / (M : ℚ)) + (1 / 3 : ℚ) * ∑ M ∈ smoothBox E l, chi M / (M : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M hM
    have hM3 := (smoothBox_props E l hl M hM).2.2
    rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
    · simp only [cM, chi, h1, ↓reduceIte]; ring
    · have hne : M % 3 ≠ 1 := by omega
      simp only [cM, chi, hne, ↓reduceIte]; ring
  have hsum1 : ∑ M ∈ smoothBox E l, (1 / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod :=
    sum_smoothBox_mult E (fun M => 1 / (M : ℚ)) (by norm_num)
      (fun a b _ _ _ _ => by push_cast; ring) l hnd hl
  have hsum2 : ∑ M ∈ smoothBox E l, (chi M / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod := by
    apply sum_smoothBox_mult E (fun M => chi M / (M : ℚ)) (by simp [chi])
    · intro a b _ _ ha3 hb3
      have hchi : chi (a * b) = chi a * chi b := by
        rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;>
          rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb | hb <;>
          simp [chi, Nat.mul_mod, ha, hb]
      rw [hchi]; push_cast; ring
    · exact hnd
    · exact hl
  have hlist_le : ∀ (L : List ℕ) (g h : ℕ → ℚ),
      (∀ r ∈ L, 0 ≤ g r ∧ g r ≤ h r) → (L.map g).prod ≤ (L.map h).prod := by
    intro L g h hgh
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hrt := hgh r (List.mem_cons_self ..)
      have iht := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
      have hnn : 0 ≤ (t.map g).prod :=
        List.prod_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hgh x (List.mem_cons_of_mem _ hx)).1)
      have hnn2 : 0 ≤ h r := hrt.1.trans hrt.2
      exact mul_le_mul hrt.2 iht hnn hnn2
  have hprod1 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
    field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
  have hprod2 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hl r hr).1).mp (Nat.dvd_of_mod_eq_zero h0)
      have := (hl r hr).2; omega
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
    · simp only [chi, h1, ↓reduceIte]
      have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
    · have hne : r % 3 ≠ 1 := by omega
      simp only [chi, hne, ↓reduceIte]
      have hneg : ∀ k : ℕ, ((-1 : ℚ) / (r : ℚ)) ^ k = (-(1 / (r : ℚ))) ^ k := fun k => by ring
      simp only [hneg]
      have hg := geom_sum_odd_neg (1 / (r : ℚ)) (by positivity) (by rw [div_le_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r + 1 by linarith).ne']
  linarith

private theorem loss_product_inv {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ t ∈ T, 0 ≤ f t) (hf1 : ∀ t ∈ T, f t ≤ 1) :
    1 - ∑ t ∈ T, f t ≤ ∏ t ∈ T, (1 - f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self _ _)
    have ha1 := hf1 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun t ht => hf0 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hf1 t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ s, f t := Finset.sum_nonneg fun t ht => hf0 t (Finset.mem_insert_of_mem ht)
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hsum]

-- Section 4: Unitary perfect setup, path_roots4, and checkLeaf / checkTree soundness.

private theorem list_prod_le_pow {l : List ℕ} {f : ℕ → ℚ} {B : ℚ}
    (hf0 : ∀ r ∈ l, 0 ≤ f r) (hfB : ∀ r ∈ l, f r ≤ B) (hB : 0 ≤ B) :
    (l.map f).prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha0 := hf0 a (List.mem_cons_self ..)
    have haB := hfB a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfB x (List.mem_cons_of_mem _ hx))
    have hnn : 0 ≤ (t.map f).prod := List.prod_nonneg (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf0 x (List.mem_cons_of_mem _ hx))
    exact mul_le_mul haB iht hnn hB


private theorem checkLeafGen_S_prod
    {n : ℕ} {S : Finset ℕ} {eFn : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hexp : ∀ r ∈ S, eFn r ≤ n.factorization r)
    {fixed : List ℕ} {rest : Finset ℕ} {lo : ℕ}
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r) (hlo7 : 7 ≤ lo)
    (hrcard : rest.card = 5 - fixed.length) :
    ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eFn r).prod *
      (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length) := by
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : ∏ r ∈ fixed.toFinset, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eFn r).prod := by
    rw [← List.prod_toFinset _ hnd_fix]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    have hrS := hfix_sub hr
    have hge : (1 : ℚ) ≤ r := by exact_mod_cast (by have := (hS7 r hrS).2; omega : 1 ≤ r)
    have he := hexp r hrS
    gcongr
  have h2 : ∏ r ∈ rest, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length) := by
    rw [← hrcard, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    have hrS := hrest_sub hr
    have h2le : 2 ≤ n.factorization r := by
      obtain ⟨rp, _, rsq⟩ := (hS r).mp hrS
      exact (rp.pow_dvd_iff_le_factorization hn.2.ne').mp rsq
    have hlo_r : (lo : ℚ) ≤ r := by exact_mod_cast hlo r hr
    have hlo1 : (1 : ℚ) ≤ lo := by exact_mod_cast (by omega : 1 ≤ lo)
    have hr1 : (1 : ℚ) ≤ r := by linarith
    have hpow1 : (lo : ℚ) ^ 2 ≤ (r : ℚ) ^ 2 := by gcongr
    have hpow2 : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ n.factorization r := pow_le_pow_right₀ hr1 h2le
    have hpos : (0 : ℚ) < (lo : ℚ) ^ 2 := by positivity
    have : 1 / (r : ℚ) ^ n.factorization r ≤ 1 / (lo : ℚ) ^ 2 :=
      one_div_le_one_div_of_le hpos (hpow1.trans hpow2)
    linarith
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity)
    (List.prod_nonneg fun y hy => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy; positivity)

private theorem smooth_char_bound_Gen
    {S : Finset ℕ} (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    {fixed em : List ℕ} {rest Ms : Finset ℕ} {lo : ℕ}
    (hnd_fix : fixed.Nodup) (hem_nd : em.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r) (hlo7 : 7 ≤ lo)
    (hrcard : rest.card = 5 - fixed.length)
    (hdisj_M : Disjoint Ms em.toFinset)
    (hF_prop : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S) :
    ∑ M ∈ Ms, cM M / (M : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
  classical
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub (List.mem_toFinset.mpr hr))
  have hrest_p : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hrest_sub hr)
  let rList := rest.toList
  have hrnd : rList.Nodup := Finset.nodup_toList rest
  have hrlen : rList.length = 5 - fixed.length := by
    dsimp only [rList]; rw [Finset.length_toList, hrcard]
  let allL := fixed ++ rList
  have hall_nd : allL.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_fix, hrnd, fun a haf b hbr hab => ?_⟩
    subst hab
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr haf) (Finset.mem_toList.mp hbr)
  have hall_p : ∀ r ∈ allL, r.Prime ∧ 7 ≤ r := by
    intro r hr
    rcases List.mem_append.mp hr with hf | hrl
    · exact hfix_p r hf
    · exact hrest_p r (Finset.mem_toList.mp hrl)
  have hall_fin : allL.toFinset = S := by
    rw [List.toFinset_append, Finset.toList_toFinset, hunion]
  have hchar := smooth_char_bound allL hall_nd hall_p (Ms ∪ em.toFinset) (fun M hM => by rw [hall_fin]; exact hF_prop M hM)
  rw [Finset.sum_union hdisj_M, List.sum_toFinset _ hem_nd] at hchar
  simp only [allL, List.map_append, List.prod_append] at hchar
  have hlo_q : (7 : ℚ) ≤ lo := by exact_mod_cast hlo7
  have hC_pos : (0 : ℚ) ≤ (lo : ℚ) / ((lo : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  have hr_sp : (rList.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod ≤
      ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
      exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact hC_pos
  have hr_sm : (rList.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod ≤
      ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      split_ifs
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact hC_pos
  have hfix_sp_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod :=
    List.prod_nonneg fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
      exact div_nonneg (by linarith) (by linarith)
  have hfix_sm_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod :=
    List.prod_nonneg fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  have hm1 := mul_le_mul_of_nonneg_left hr_sp hfix_sp_nn
  have hm2 := mul_le_mul_of_nonneg_left hr_sm hfix_sm_nn
  linarith

private theorem checkLeafGen_refutes
    {n : ℕ} {S : Finset ℕ} {forbL : List ℕ} {pelig : ℕ → Bool} {eFn ibFn : ℕ → ℕ}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (_h3 : n.factorization 3 = 1)
    (_ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eFn r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pelig p = true ∧ (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pelig p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (hleaf : checkLeafGen pelig w forbL eFn ibFn fixed lo em = true) : False := by
  classical
  simp only [checkLeafGen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hleaf
  obtain ⟨⟨⟨⟨⟨hlo7, hflen⟩, hasc⟩, hsmooth⟩, hib_even⟩, htail_lt, hstrict⟩ := hleaf
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub (List.mem_toFinset.mpr hr))
  have hrcard : rest.card = 5 - fixed.length := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd_fix] at hcu
    omega
  have hS_prod := checkLeafGen_S_prod hn hS hS7 hexp hnd_fix hdisj hunion hlo hlo7 hrcard
  let g : ℕ → ℕ × ℕ := fun p => ((p + 1).factorization 2 - 1, ordCompl[2] (p + 1))
  let valM : ℕ × ℕ → ℕ := fun t => 2 ^ (t.1 + 1) * t.2
  have hg_eq : ∀ p ∈ L, valM (g p) = p + 1 ∧ 0 < (g p).2 ∧ (g p).2 % 3 ≠ 0 ∧ (valM (g p)) % 3 = 2 := by
    intro p hp
    obtain ⟨hpr, hp7, hp6, _, _, _, _, _⟩ := hL_mem p hp
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hv1 : 1 ≤ (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hfac : 2 ^ ((p + 1).factorization 2) * ordCompl[2] (p + 1) = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hveq : valM (g p) = p + 1 := by
      dsimp only [valM, g]
      rw [Nat.sub_add_cancel hv1, hfac]
    have hMpos : 0 < (g p).2 := Nat.pos_of_ne_zero (fun h0 => by
      dsimp only [g] at h0; dsimp only [valM, g] at hveq; rw [h0, mul_zero] at hveq; omega)
    have hM3 : (g p).2 % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact ⟨hveq, hMpos, hM3, by rw [hveq]; omega⟩
  let T := L.image g
  have hbij : ∏ p ∈ L, w p = ∏ t ∈ T, w (valM t - 1) := by
    dsimp only [T]
    rw [Finset.prod_image (by
      intro p hp q hq heq
      have ep := (hg_eq p hp).1
      have eq' := (hg_eq q hq).1
      rw [heq] at ep
      omega)]
    apply Finset.prod_congr rfl
    intro p hp
    have ep := (hg_eq p hp).1
    have : valM (g p) - 1 = p := by omega
    rw [this]
  have hem_pw := nodup_of_isStrictAsc em hasc
  have hem_nd : em.Nodup := hem_pw.imp (fun h => ne_of_lt h)
  let emFin : Finset ℕ := em.toFinset
  let T_in := T.filter fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2
  let T_out := T.filter fun t => ¬ (t.2 ∈ emFin ∧ t.1 < ibFn t.2)
  have hprod_in : ∏ t ∈ T_in, w (valM t - 1) ≤
      (em.map (prodMGen pelig w fixed forbL ibFn)).prod := by
    let capT : ℕ × ℕ → ℚ := fun t =>
      let p := valM t - 1
      if !(fixed.contains p) && !(forbL.contains p) && pelig p then w p else 1
    have hcap1 : ∀ t : ℕ × ℕ, 1 ≤ capT t := by
      intro t
      dsimp only [capT]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        exact hw_elig _ hc.2
      · exact le_rfl
    have hTin_le : ∀ t ∈ T_in, w (valM t - 1) ≤ capT t := by
      intro t ht
      obtain ⟨htT, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp htT
      have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      obtain ⟨_, _, _, _, hpS, hpFL, hpel, _⟩ := hL_mem p hpL
      have hpfix : p ∉ fixed := fun hm => hpS (hfix_sub (List.mem_toFinset.mpr hm))
      have hcond : (!(fixed.contains p) && !(forbL.contains p) && pelig p) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_false]
        exact ⟨⟨hpfix, hpFL⟩, hpel⟩
      dsimp only [capT]
      rw [hpeq, if_pos hcond]
    let Bbox : Finset (ℕ × ℕ) := emFin.biUnion fun M => (Finset.range (ibFn M)).image fun i => (i, M)
    have hsubB : T_in ⊆ Bbox := by
      intro t ht
      obtain ⟨_, hMem, hlt⟩ := Finset.mem_filter.mp ht
      simp only [Bbox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨t.2, hMem, t.1, hlt, Prod.eta t⟩
    have hstep1 : ∏ t ∈ T_in, w (valM t - 1) ≤ ∏ t ∈ T_in, capT t :=
      Finset.prod_le_prod (fun t ht => by
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
        rw [hpeq]; exact zero_le_one.trans (hw_bnd p hpL).1) hTin_le
    have hstep2 : ∏ t ∈ T_in, capT t ≤ ∏ t ∈ Bbox, capT t := by
      rw [← Finset.prod_sdiff hsubB]
      have h1 : 1 ≤ ∏ t ∈ Bbox \ T_in, capT t := by
        induction (Bbox \ T_in) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have := hcap1 a
          nlinarith
      have h2 : 0 ≤ ∏ t ∈ T_in, capT t := Finset.prod_nonneg fun t _ => zero_le_one.trans (hcap1 t)
      nlinarith
    have hBbox_eq : ∏ t ∈ Bbox, capT t = (em.map (prodMGen pelig w fixed forbL ibFn)).prod := by
      rw [← List.prod_toFinset _ hem_nd]
      dsimp only [Bbox]
      rw [Finset.prod_biUnion (by
        intro M1 _ M2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (congrArg Prod.snd heq).symm)]
      apply Finset.prod_congr rfl
      intro M _
      rw [Finset.prod_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
      dsimp only [prodMGen, capT, valM]
      rw [← List.prod_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range]
    exact (hstep1.trans hstep2).trans (le_of_eq hBbox_eq)
  have hout_term : ∀ t ∈ T_out, (0 : ℚ) < valM t ∧ 2 ≤ (valM t : ℚ) ∧
      w (valM t - 1) ≤ (1 - 2 / (valM t : ℚ))⁻¹ := by
    intro t ht
    obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    have hpeq := (hg_eq p hpL).1
    have hp7 := (hL_mem p hpL).2.1
    have hMpos : (0 : ℚ) < (valM (g p) : ℚ) := by exact_mod_cast (by omega : 0 < valM (g p))
    have hMge : (8 : ℚ) ≤ (valM (g p) : ℚ) := by exact_mod_cast (by omega : 8 ≤ valM (g p))
    refine ⟨hMpos, by linarith, ?_⟩
    have hsub1 : valM (g p) - 1 = p := by omega
    rw [hsub1]
    have hwb := (hw_bnd p hpL).2
    refine hwb.trans ?_
    have hpc : (p : ℚ) = (valM (g p) : ℚ) - 1 := by
      have : (p : ℚ) + 1 = (valM (g p) : ℚ) := by exact_mod_cast hpeq.symm
      linarith
    rw [hpc]
    have hne : (valM (g p) : ℚ) ≠ 0 := hMpos.ne'
    have hsub2 : (1 : ℚ) - 2 / (valM (g p) : ℚ) = ((valM (g p) : ℚ) - 2) / (valM (g p) : ℚ) := by
      field_simp [hne]
    rw [hsub2, inv_div]
    apply le_of_eq
    congr 1 <;> ring
  have hprod_out_le : ∏ t ∈ T_out, w (valM t - 1) ≤ (∏ t ∈ T_out, (1 - 2 / (valM t : ℚ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro t ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    · intro t ht; exact (hout_term t ht).2.2
  let T_out1 := T_out.filter fun t => t.2 ∈ emFin
  let T_out2 := T_out.filter fun t => t.2 ∉ emFin
  have hsum_out1 : ∑ t ∈ T_out1, 2 / (valM t : ℚ) ≤
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (ibFn M) * (M : ℚ))).sum := by
    rw [← List.sum_toFinset _ hem_nd]
    have hfiber : ∑ t ∈ T_out1, 2 / (valM t : ℚ) =
        ∑ M ∈ emFin, ∑ t ∈ T_out1.filter (fun t => t.2 = M), 2 / (valM t : ℚ) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun t ht => (Finset.mem_filter.mp ht).2)]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro M hMem
    let fm := T_out1.filter (fun t => t.2 = M)
    change ∑ t ∈ fm, 2 / (valM t : ℚ) ≤ _
    by_cases hne : fm.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hM_eq : (g p0).2 = M := (Finset.mem_filter.mp ht0).2
      have hMpos : 0 < M := hM_eq ▸ (hg_eq p0 hp0L).2.1
      have hM3 : M % 3 ≠ 0 := hM_eq ▸ (hg_eq p0 hp0L).2.2.1
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          have ex := (Finset.mem_filter.mp hx).2
          have ey := (Finset.mem_filter.mp hy).2
          exact Prod.ext heq (ex.trans ey.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        have hM' := (Finset.mem_filter.mp ht).2
        dsimp only [valM]; rw [hM']; push_cast; rfl
      rw [hrew]
      apply sum_parity_tail hMpos hM3 (hib_even M (List.mem_toFinset.mp hMem)) I
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have hM' := (Finset.mem_filter.mp ht).2
      have ht_o1 := (Finset.mem_filter.mp ht).1
      have ht_o := (Finset.mem_filter.mp ht_o1).1
      have hnot_in := (Finset.mem_filter.mp ht_o).2
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht_o).1
      have hge : ibFn M ≤ (g p).1 := by
        have hMem' : (g p).2 ∈ emFin := hM'.symm ▸ hMem
        have : ¬ (g p).1 < ibFn (g p).2 := fun hlt => hnot_in ⟨hMem', hlt⟩
        rw [← hM']; omega
      have hmod := (hg_eq p hpL).2.2.2
      dsimp only [valM] at hmod
      rw [hM'] at hmod
      exact ⟨hge, hmod⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      dsimp only [cM]
      split_ifs <;> positivity
  have hsum_out2 : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
    let Ms := T_out2.image Prod.snd
    have hdisj_M : Disjoint Ms emFin := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
      exact (Finset.mem_filter.mp ht).2 hM2
    have hfiber : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤ ∑ M ∈ Ms, cM M / (M : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun t ht => Finset.mem_image_of_mem _ ht)]
      apply Finset.sum_le_sum
      intro M hM
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hM
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hMpos := (hg_eq p0 hp0L).2.1
      have hM3 := (hg_eq p0 hp0L).2.2.1
      let fm := T_out2.filter fun t => t.2 = (g p0).2
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * ((g p0).2 : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          exact Prod.ext heq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [valM]; rw [(Finset.mem_filter.mp ht).2]; push_cast; rfl
      rw [hrew]
      have h0 := sum_parity_tail (ib := 0) hMpos hM3 (by decide) I (by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        have hM' := (Finset.mem_filter.mp ht).2
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
        have hmod := (hg_eq p hpL).2.2.2
        dsimp only [valM] at hmod
        rw [hM'] at hmod
        exact ⟨Nat.zero_le _, hmod⟩)
      simpa using h0
    have hF_prop : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S := by
      intro M hM
      rcases Finset.mem_union.mp hM with hM1 | hM2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        exact ⟨(hg_eq p hpL).2.1, (hL_mem p hpL).2.2.2.2.2.2.2⟩
      · have hsm := primeFactors_of_isSmooth (fun r hr => (hfix_p r hr).1) (hsmooth M (List.mem_toFinset.mp hM2))
        exact ⟨hsm.1, hsm.2.trans hfix_sub⟩
    exact hfiber.trans (smooth_char_bound_Gen hS7 hnd_fix hem_nd hdisj hunion hlo hlo7 hrcard hdisj_M hF_prop)
  have hsum_out : ∑ t ∈ T_out, 2 / (valM t : ℚ) ≤
      (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
        (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
       (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (ibFn M) * (M : ℚ))).sum := by
    have hsp := (Finset.sum_filter_add_sum_filter_not T_out (fun t => t.2 ∈ emFin) (fun t => 2 / (valM t : ℚ))).symm
    change ∑ t ∈ T_out, 2 / (valM t : ℚ) = (∑ t ∈ T_out1, 2 / (valM t : ℚ)) + ∑ t ∈ T_out2, 2 / (valM t : ℚ) at hsp
    linarith only [hsp, hsum_out1, hsum_out2]
  set tailVal : ℚ := (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
     ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
     (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
    (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (ibFn M) * (M : ℚ))).sum
  have hloss := loss_product_inv T_out (fun t => 2 / (valM t : ℚ))
    (fun t ht => div_nonneg (by norm_num) (hout_term t ht).1.le)
    (fun t ht => (div_le_one (hout_term t ht).1).mpr (hout_term t ht).2.1)
  have hpos1 : 0 < 1 - tailVal := by linarith
  have hprod_out : ∏ t ∈ T_out, w (valM t - 1) ≤ (1 - tailVal)⁻¹ :=
    hprod_out_le.trans (inv_anti₀ hpos1 (by linarith))
  have hL_le : ∏ p ∈ L, w p ≤ (em.map (prodMGen pelig w fixed forbL ibFn)).prod * (1 - tailVal)⁻¹ := by
    rw [hbij, ← Finset.prod_filter_mul_prod_filter_not T (fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2) (fun t => w (valM t - 1))]
    have hnn1 : 0 ≤ ∏ t ∈ T_in, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    have hnn2 : 0 ≤ ∏ t ∈ T_out, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    exact mul_le_mul hprod_in hprod_out hnn2 (hnn1.trans hprod_in)
  have hbase_nn : 0 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) := by positivity
  have hS_nn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hL_nn : 0 ≤ ∏ p ∈ L, w p := Finset.prod_nonneg fun p hp => zero_le_one.trans (hw_bnd p hp).1
  have hcomb : (2 : ℚ) ≤
      ((4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
        (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eFn r).prod *
        (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length)) *
      (em.map (prodMGen pelig w fixed forbL ibFn)).prod * (1 - tailVal)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hS_prod hbase_nn
    have h2 := mul_le_mul h1 hL_le hL_nn (mul_nonneg hbase_nn (hS_nn.trans hS_prod))
    calc (2 : ℚ) ≤ _ := hprod_lb
      _ ≤ _ := h2
      _ = _ := by ring
  have hmul_pos := mul_le_mul_of_nonneg_right hcomb hpos1.le
  rw [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one] at hmul_pos
  linarith

private theorem checkTree_classify
    {n : ℕ} {S : Finset ℕ} {forbP forbL skip : List ℕ} {stopAllowed allowT ban7 ban13 e11 e19 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hnt : ¬ (S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79}))
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (hskip : ∀ r ∈ S, r ∉ skip)
    (t : CaseTree) :
    ∀ (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ),
      fixed.Nodup → Disjoint fixed.toFinset rest → fixed.toFinset ∪ rest = S →
      (∀ r ∈ rest, lo ≤ r) →
      checkTree stopAllowed allowT forbP ban7 ban13 w forbL skip e11 e19 fixed lo t = true →
      (if stopAllowed then (11 ∈ S ∧ 17 ∈ S ∧ 19 ∈ S) else False) := by
  induction t with
  | L em =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    exact False.elim (checkLeafGen_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_bnd hw_elig hprod_lb
      fixed rest lo em hnd hdisj hunion hlo hchk)
  | S111719 =>
    intro fixed rest lo _ _ hunion _ hchk
    simp only [checkTree, Bool.and_eq_true, list_contains_true] at hchk
    obtain ⟨⟨⟨hs, h11⟩, h17⟩, h19⟩ := hchk
    rw [hs, if_pos rfl]
    have hsub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
    exact ⟨hsub (List.mem_toFinset.mpr h11), hsub (List.mem_toFinset.mpr h17), hsub (List.mem_toFinset.mpr h19)⟩
  | T =>
    intro fixed rest lo hnd hdisj hunion _ hchk
    exfalso
    simp only [checkTree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd] at hcu
    rcases hchk.2 with h1 | h2
    · rw [h1] at hcu hunion
      have hlen : ([79, 41, 19, 17, 11] : List ℕ).length = 5 := rfl
      have hrest0 : rest = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hrest0, Finset.union_empty] at hunion
      have hfin : ([79, 41, 19, 17, 11] : List ℕ).toFinset = {11, 17, 19, 41, 79} := by decide
      apply hnt; left; exact hunion.symm.trans hfin
    · rw [h2] at hcu hunion
      have hlen : ([79, 53, 19, 17, 11] : List ℕ).length = 5 := rfl
      have hrest0 : rest = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hrest0, Finset.union_empty] at hunion
      have hfin : ([79, 53, 19, 17, 11] : List ℕ).toFinset = {11, 17, 19, 53, 79} := by decide
      apply hnt; right; exact hunion.symm.trans hfin
  | B p withP geNext ihP ihNext =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hchk
    obtain ⟨⟨⟨⟨hlop, hp400⟩, hgap⟩, hchkP⟩, hchkN⟩ := hchk
    have hno_lt : ∀ r ∈ rest, p ≤ r := by
      intro r hr
      by_contra hlt
      have hrl : r < p := by omega
      have h1 := hgap r hrl
      have hge := hlo r hr
      have hrS : r ∈ S := hunion ▸ Finset.mem_union_right _ hr
      have hrp := hS7 r hrS
      have hp400r := isPrime400_of_prime hrp.1 hrp.2
      have hcond : ¬ (r < lo ∨ (!isPrime400 r) = true) := by simp [hp400r]; omega
      rw [if_neg hcond] at h1
      simp only [Bool.or_eq_true, list_contains_true] at h1
      rcases h1 with hfix | hsk
      · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hfix) hr
      · exact hskip r hrS hsk
    by_cases hpR : p ∈ rest
    · have hp_nfix : p ∉ fixed := fun hm =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) hpR
      have hnd' : (p :: fixed).Nodup := List.nodup_cons.mpr ⟨hp_nfix, hnd⟩
      have hdisj' : Disjoint (p :: fixed).toFinset (rest.erase p) := by
        rw [List.toFinset_cons, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p rest, Disjoint.mono_right (Finset.erase_subset p rest) hdisj⟩
      have hunion' : (p :: fixed).toFinset ∪ rest.erase p = S := by
        rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hpR, hunion]
      have hlo' : ∀ r ∈ rest.erase p, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r (Finset.mem_of_mem_erase hr)
        have hne := Finset.ne_of_mem_erase hr
        omega
      exact ihP (p :: fixed) (rest.erase p) (p + 1) hnd' hdisj' hunion' hlo' hchkP
    · have hlo' : ∀ r ∈ rest, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r hr
        have hne : r ≠ p := fun h => hpR (h ▸ hr)
        omega
      exact ihNext fixed rest (p + 1) hnd hdisj hunion hlo' hchkN

private theorem checkTreeK_classify
    {n : ℕ} {S : Finset ℕ} {fixedBase forbP forbL skip : List ℕ}
    {allowT allowH ban7 ban13 leaf61 ban11 e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hnt : ¬ (S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79}))
    (hexp : ∀ r ∈ S, eMinK e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (hskip : ∀ r ∈ S, r ∉ skip)
    (t : CaseTreeK) :
    ∀ (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ),
      fixed.Nodup → Disjoint fixed.toFinset rest → fixed.toFinset ∪ rest = S →
      (∀ r ∈ rest, lo ≤ r) →
      checkTreeK allowT allowH fixedBase forbP ban7 ban13 leaf61 ban11 w forbL skip
        e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 fixed lo t = true →
      (if allowH then (S = {11, 17, 19, 29, 79} ∨ S = {11, 17, 19, 41, 53} ∨
        S = {11, 17, 19, 79, 97} ∨ S = {11, 17, 19, 79, 83} ∨ S = {11, 17, 19, 23, 79}) else False) := by
  induction t with
  | L ibDef em =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    exact False.elim (checkLeafGen_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_bnd hw_elig hprod_lb
      fixed rest lo em hnd hdisj hunion hlo hchk)
  | T =>
    intro fixed rest lo hnd hdisj hunion _ hchk
    exfalso
    simp only [checkTreeK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd] at hcu
    rcases hchk.2 with h1 | h2
    · rw [h1] at hcu hunion
      have hlen : ([79, 41, 11, 17, 19] : List ℕ).length = 5 := rfl
      have hrest0 : rest = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hrest0, Finset.union_empty] at hunion
      have hfin : ([79, 41, 11, 17, 19] : List ℕ).toFinset = {11, 17, 19, 41, 79} := by decide
      apply hnt; left; exact hunion.symm.trans hfin
    · rw [h2] at hcu hunion
      have hlen : ([79, 53, 11, 17, 19] : List ℕ).length = 5 := rfl
      have hrest0 : rest = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hrest0, Finset.union_empty] at hunion
      have hfin : ([79, 53, 11, 17, 19] : List ℕ).toFinset = {11, 17, 19, 53, 79} := by decide
      apply hnt; right; exact hunion.symm.trans hfin
  | H a b =>
    intro fixed rest lo hnd hdisj hunion _ hchk
    simp only [checkTreeK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨haH, hfix_eq⟩, hcases⟩ := hchk
    rw [haH, if_pos rfl]
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd, hfix_eq] at hcu
    have hlen : ([b, a, 11, 17, 19] : List ℕ).length = 5 := rfl
    have hrest0 : rest = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hfix_eq, hrest0, Finset.union_empty] at hunion
    have mk5 : ∀ x y : ℕ, ([y, x, 11, 17, 19] : List ℕ).toFinset = {11, 17, 19, x, y} := by
      intro x y
      ext z; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← hunion, mk5 a b]
    rcases hcases with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · left; decide
    · right; left; decide
    · right; right; left; decide
    · right; right; right; left; decide
    · right; right; right; right; decide
  | B p withP geNext ihP ihNext =>
    intro fixed rest lo hnd hdisj hunion hlo hchk
    simp only [checkTreeK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hchk
    obtain ⟨⟨⟨⟨hlop, hp400⟩, hgap⟩, hchkP⟩, hchkN⟩ := hchk
    have hno_lt : ∀ r ∈ rest, p ≤ r := by
      intro r hr
      by_contra hlt
      have hrl : r < p := by omega
      have h1 := hgap r hrl
      have hge := hlo r hr
      have hrS : r ∈ S := hunion ▸ Finset.mem_union_right _ hr
      have hrp := hS7 r hrS
      have hp400r := isPrime400_of_prime hrp.1 hrp.2
      have hcond : ¬ (r < lo ∨ (!isPrime400 r) = true) := by simp [hp400r]; omega
      rw [if_neg hcond] at h1
      simp only [Bool.or_eq_true, list_contains_true] at h1
      rcases h1 with hfix | hsk
      · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hfix) hr
      · exact hskip r hrS hsk
    by_cases hpR : p ∈ rest
    · have hp_nfix : p ∉ fixed := fun hm =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm) hpR
      have hnd' : (p :: fixed).Nodup := List.nodup_cons.mpr ⟨hp_nfix, hnd⟩
      have hdisj' : Disjoint (p :: fixed).toFinset (rest.erase p) := by
        rw [List.toFinset_cons, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p rest, Disjoint.mono_right (Finset.erase_subset p rest) hdisj⟩
      have hunion' : (p :: fixed).toFinset ∪ rest.erase p = S := by
        rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hpR, hunion]
      have hlo' : ∀ r ∈ rest.erase p, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r (Finset.mem_of_mem_erase hr)
        have hne := Finset.ne_of_mem_erase hr
        omega
      exact ihP (p :: fixed) (rest.erase p) (p + 1) hnd' hdisj' hunion' hlo' hchkP
    · have hlo' : ∀ r ∈ rest, p + 1 ≤ r := by
        intro r hr
        have hge := hno_lt r hr
        have hne : r ≠ p := fun h => hpR (h ▸ hr)
        omega
      exact ihNext fixed rest (p + 1) hnd hdisj hunion hlo' hchkN

private theorem validU_of_child {n : ℕ} {S N P : Finset ℕ}
    (_hn0 : n ≠ 0)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S)
    (hf : (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
          (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1))
    (hN : N = insert 3 S)
    {fixedBase forbP : List ℕ} {kL lo : ℕ} {ban7 ban13 leaf61 : Bool}
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hS_src : ∀ r ∈ S, r ∈ fixedBase ∨ (0 < kL ∧ lo ≤ r ∧ r ≠ 13 ∧ (ban13 = true → r ≠ 103)))
    (hforbP : ∀ p ∈ P, p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ P, p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ P, ¬ 61 ∣ p + 1)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hcN : c ∉ N) (hcd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ N → q ∣ p + 1 → c ≤ q) :
    ∀ fuel m : ℕ, 0 < m → m < 2 ^ fuel → m ∣ ((p + 1) / c) →
      validU fixedBase forbP kL lo c ban7 ban13 leaf61 fuel m = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hmpos hmlt _
    simp only [pow_zero] at hmlt
    have hm1 : m = 1 := by omega
    subst hm1; rfl
  | succ fuel ih =>
    intro m hmpos hmlt hmdvd
    simp only [validU]
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp
    · rw [if_neg hm1]
      have hm_ge2 : 2 ≤ m := by omega
      let q := m.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq_u : q ∣ (p + 1) / c := hqm.trans hmdvd
      have hdivmul : (p + 1) / c * c = p + 1 := by rw [mul_comm, Nat.mul_div_cancel' hcd]
      have hqp1 : q ∣ p + 1 := hq_u.trans ⟨c, hdivmul.symm⟩
      have hp6 : p % 6 = 1 := (hP p hp).2.2.1
      have hq_ne3 : q ≠ 3 := by
        intro hq3
        have hqp1' : 3 ∣ p + 1 := hq3 ▸ hqp1
        have : (p + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hqp1'
        omega
      have hq_ok :
          ((q == 2) ||
            fixedBase.contains q ||
            (decide (0 < kL ∧ lo ≤ q ∧ 7 ≤ q ∧ q ≠ 13) && (!ban13 || decide (q ≠ 103))) ||
            (decide (c < q ∧ q % 6 = 1 ∧ q % 5 ≠ 4) &&
              !(forbP.contains q) &&
              (!ban7 || decide (q ≠ 7 ∧ (q = 13 ∨ q % 7 ≠ 6))) &&
              (!ban13 || decide (q ≠ 13 ∧ (q = 103 ∨ q % 13 ≠ 12))) &&
              (!leaf61 || decide (q ≠ 61)) &&
              decide (m % (q * q) ≠ 0))) = true := by
        by_cases hq2 : q = 2
        · simp [hq2]
        · by_cases hqS : q ∈ S
          · rcases hS_src q hqS with hfix | hrest
            · simp only [Bool.or_eq_true, list_contains_true]
              left; left; right; exact hfix
            · have h7q := (hS7 q hqS).2
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left; right
              refine ⟨⟨hrest.1, hrest.2.1, h7q, hrest.2.2.1⟩, ?_⟩
              cases ban13 with
              | false => exact Or.inl rfl
              | true => exact Or.inr (hrest.2.2.2 rfl)
          · have hqN : q ∉ N := by
              rw [hN, Finset.mem_insert]
              rintro (h | h)
              · exact hq_ne3 h
              · exact hqS h
            have hqP : q ∈ P := hf.1 q hq_pr hq2 hqN p hp hqp1
            have hqinfo := hP q hqP
            have hcP := hP c hc
            have hc_nsq : ¬ c * c ∣ p + 1 := hf.2 c hcP.1 (by have := hcP.2.1; omega) hcN p hp
            have hc_neq : c ≠ q := by
              intro hceq
              have hq_u' : c ∣ (p + 1) / c := hceq ▸ hq_u
              exact hc_nsq (by rw [← Nat.mul_div_cancel' hcd]; exact mul_dvd_mul_left c hq_u')
            have hcltq : c < q := lt_of_le_of_ne (hmin q hq_pr hq2 hqN hqp1) hc_neq
            have hq_nsq : ¬ q * q ∣ p + 1 := hf.2 q hq_pr hq2 hqN p hp
            have hqm2 : m % (q * q) ≠ 0 := by
              intro h0
              exact hq_nsq ((Nat.dvd_of_mod_eq_zero h0).trans (hmdvd.trans ⟨c, hdivmul.symm⟩))
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              list_contains_false, decide_eq_true_eq]
            right
            refine ⟨⟨⟨⟨⟨⟨hcltq, hqinfo.2.2.1, hqinfo.2.2.2.1⟩, hforbP q hqP⟩, ?_⟩, ?_⟩, ?_⟩, hqm2⟩
            · cases ban7 with
              | false => exact Or.inl rfl
              | true =>
                right
                refine ⟨?_, hban7 rfl q hqP⟩
                intro hq7
                have : c < 7 := hq7 ▸ hcltq
                have := hcP.2.1
                omega
            · cases ban13 with
              | false => exact Or.inl rfl
              | true =>
                right
                refine ⟨?_, hban13 rfl q hqP⟩
                intro hq13
                have h13p : 13 ∣ p + 1 := hq13 ▸ hqp1
                rcases hban13 rfl p hp with rfl | hne13
                · have h104 : c ∣ 104 := hcd
                  have hc7 := hcP.2.1
                  have hcpr := hcP.1
                  have hce13 : c = 13 := by
                    have h104eq : 104 = 2 ^ 3 * 13 := by decide
                    rw [h104eq] at h104
                    rcases hcpr.dvd_mul.mp h104 with hpow | h13d
                    · have := (Nat.prime_dvd_prime_iff_eq hcpr Nat.prime_two).mp (hcpr.dvd_of_dvd_pow hpow)
                      omega
                    · exact (Nat.prime_dvd_prime_iff_eq hcpr (by decide)).mp h13d
                  omega
                · have : (p + 1) % 13 = 0 := Nat.mod_eq_zero_of_dvd h13p
                  exact hne13 (by omega)
            · cases leaf61 with
              | false => exact Or.inl rfl
              | true =>
                right
                intro hq61
                exact hleaf61 rfl p hp (hq61 ▸ hqp1)
      have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hmpos hqm) hq_pr.pos
      have hmq_lt : m / q < 2 ^ fuel := by
        have hq2le : 2 ≤ q := hq_pr.two_le
        have : 2 * (m / q) ≤ m := by
          have := Nat.div_mul_le_self m q
          nlinarith
        rw [pow_succ'] at hmlt
        omega
      have hmq_dvd : m / q ∣ (p + 1) / c := (Nat.div_dvd_of_dvd hqm).trans hmdvd
      rw [Bool.and_eq_true]
      exact ⟨hq_ok, ih (m / q) hmq_pos hmq_lt hmq_dvd⟩

private theorem refuteK_core
    {n : ℕ} {S : Finset ℕ} {fixedBase forbP forbL : List ℕ}
    {kL loTab : ℕ} {ban7 ban13 leaf61 ban11 : Bool} {root : WTree}
    (htab : checkWTreeK fixedBase forbP kL loTab ban7 ban13 leaf61 ban11 root root = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hfix_sub : fixedBase.toFinset ⊆ S)
    (hS_src : ∀ r ∈ S, r ∈ fixedBase ∨ (0 < kL ∧ loTab ≤ r ∧ r ≠ 13 ∧ (ban13 = true → r ≠ 103)))
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hban11 : ban11 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL) :
    ∃ L : Finset ℕ,
      (∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
        pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true ∧
        isPrimeK p = true ∧ (ordCompl[2] (p + 1)).primeFactors ⊆ S) ∧
      (∀ p ∈ L, 1 ≤ root.lookup p ∧ root.lookup p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p : ℕ, pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true → 1 ≤ root.lookup p) ∧
      2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
        (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, root.lookup p) := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have hn0 := hn.2.ne'
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    have hmem := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem hmem)
  have hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    have ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := hsimp p hm h2 pe
    have h3ne : p ≠ 3 := fun h => ho (h ▸ Finset.mem_insert_self 3 S)
    have hmod : p % 3 ≠ 0 := fun h0 =>
      h3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p % 5 ≠ 4 := by
      intro m
      apply hn5
      exact Erdos1052H2R3.factor_dvd_n (d := 1) hn pp pn (by decide) (by decide)
        (by simp [pe]) (by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega)
    exact ⟨pp, by omega, by omega, pf, fun h => ho (Finset.mem_insert_of_mem h)⟩
  have hPel : ∀ p ∈ P, pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true := fun p hp => by
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hp
    exact pseudoEligK_of_prime pp h7 h6 h5 (fun h => hpS (hfix_sub (List.mem_toFinset.mpr h)))
      (hforbP p hp) (fun hb => hban7 hb p hp) (fun hb => hban13 hb p hp)
      (fun hl => hleaf61 hl p hp) (fun hb => hban11 hb p hp)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  have hallN := checkWTreeK_allNode root htab
  have hw_7_bnd : ∀ p : ℕ, 7 ≤ p →
      1 + 1 / (p : ℚ) ≤ root.lookup p ∧ root.lookup p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp7
    rcases WTree_lookup_spec root hallN p with heq | ⟨pm, hnode⟩
    · rw [heq]; exact ⟨one_add_le_B (by omega), le_rfl⟩
    · simp only [checkNodeK] at hnode
      split_ifs at hnode with h61 h7 h13
      · simp only [Bool.and_eq_true, beq_iff_eq] at h61
        obtain ⟨_, rfl⟩ := h61
        obtain ⟨h1, h2⟩ := of_decide_eq_true hnode
        exact ⟨h1, by norm_num at h2 ⊢; linarith⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at h7
        obtain ⟨_, rfl⟩ := h7
        obtain ⟨h1, h2, _⟩ := of_decide_eq_true hnode
        exact ⟨h1, by norm_num at h2 ⊢; linarith⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at h13
        obtain ⟨_, rfl⟩ := h13
        obtain ⟨h1, h2, _⟩ := of_decide_eq_true hnode
        exact ⟨h1, by norm_num at h2 ⊢; linarith⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
        exact ⟨hnode.1.2.2.1, hnode.1.2.2.2.1⟩
  have hw_elig1 : ∀ p : ℕ, pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true →
      1 ≤ root.lookup p := by
    intro p hp
    have hp7 : 7 ≤ p := by
      simp only [pseudoEligK, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1.1.1.1
    have h1 := (hw_7_bnd p hp7).1
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  obtain ⟨g, hg⟩ := exists_child N
  have hw_step : ∀ p ∈ P, ∀ c ∈ P, g p = c → (1 + 1 / (c : ℚ)) * root.lookup p ≤ root.lookup c := by
    intro p hp c hc hgp
    have hcd : c ∣ p + 1 := hgp ▸ (hg p).1
    obtain ⟨pp, pb, pm, pf, _⟩ := hP p hp
    obtain ⟨cp, cb, cm, cf, _⟩ := hP c hc
    have hle := two_mul_le cp (by omega) pp (by omega) hcd
    rcases WTree_lookup_spec root hallN c with heq | ⟨pmax, hnode⟩
    · rw [heq]
      have hwp := (hw_7_bnd p pb).2
      exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans (B_step (by omega) hle)
    · simp only [checkNodeK] at hnode
      split_ifs at hnode with h61 h7 h13
      · simp only [Bool.and_eq_true, beq_iff_eq] at h61
        exfalso; exact hleaf61 h61.1 p hp (h61.2 ▸ hcd)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h7
        obtain ⟨hb7, rfl⟩ := h7
        have hpeq : p = 13 := by
          rcases hban7 hb7 p hp with rfl | hne
          · rfl
          · exfalso; apply hne
            have : (p + 1) % 7 = 0 := Nat.mod_eq_zero_of_dvd hcd
            omega
        subst hpeq
        exact (of_decide_eq_true hnode).2.2
      · simp only [Bool.and_eq_true, beq_iff_eq] at h13
        obtain ⟨hb13, rfl⟩ := h13
        have hpeq : p = 103 := by
          rcases hban13 hb13 p hp with rfl | hne
          · rfl
          · exfalso; apply hne
            have : (p + 1) % 13 = 0 := Nat.mod_eq_zero_of_dvd hcd
            omega
        subst hpeq
        exact (of_decide_eq_true hnode).2.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hnode
        obtain ⟨⟨hp7, hpm_le, _, _, hpm_bnd⟩, hall⟩ := hnode
        by_cases hbig : pmax < p
        · have hwp := (hw_7_bnd p pb).2
          have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((pmax : ℚ) + 2) / (pmax : ℚ) := by
            have h1 := B_anti (a := pmax + 1) (b := p) (by omega) (by omega)
            have h2 : (((pmax + 1 : ℕ) : ℚ) + 1) / (((pmax + 1 : ℕ) : ℚ) - 1) =
                ((pmax : ℚ) + 2) / (pmax : ℚ) := by push_cast; ring
            rwa [h2] at h1
          exact (mul_le_mul_of_nonneg_left (hwp.trans hanti) (by positivity)).trans hpm_bnd
        · obtain ⟨u, hu⟩ := hcd
          have um : u % 6 = 2 := by
            have eq := congrArg (fun x : ℕ => x % 6) hu
            change (p + 1) % 6 = (c * u) % 6 at eq
            rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
            simpa using eq.symm
          have hcN : c ∉ N := (Finset.mem_filter.mp hc).2
          have hnsq : ¬ c * c ∣ p + 1 := hf.2.2.2.2.2.1 c cp (by omega) hcN p hp
          have huc : u % c ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            exact hnsq ⟨k, by rw [hu, hk]; ring⟩
          let t := u / 6
          have hut : 6 * t + 2 = u := by dsimp only [t]; omega
          have hpeq : (6 * t + 2) * c - 1 = p := by rw [hut, mul_comm, ← hu]; omega
          have htlt : t < pmax / (6 * c) + 2 := by
            have hcpos : 0 < 6 * c := by omega
            have hle1 : t * (6 * c) ≤ pmax + 1 := by nlinarith
            have hle2 : t ≤ (pmax + 1) / (6 * c) := (Nat.le_div_iff_mul_le hcpos).mpr hle1
            have hle3 : (pmax + 1) / (6 * c) ≤ pmax / (6 * c) + 1 := by
              apply Nat.div_le_of_le_mul
              nlinarith [Nat.div_add_mod pmax (6 * c), Nat.mod_lt pmax hcpos]
            omega
          have hupos : 0 < u := by
            by_contra h0
            have hu0 : u = 0 := by omega
            rw [hu0, mul_zero] at hu; omega
          have hult : u < 2 ^ 26 := by
            have : c * u ≤ 10000001 := by omega
            have : 7 * u ≤ c * u := Nat.mul_le_mul_right u cb
            have : (2 ^ 26 : ℕ) = 67108864 := by norm_num
            omega
          have huv : validU fixedBase forbP kL loTab c ban7 ban13 leaf61 26 u = true :=
            validU_of_child hn0 hP ⟨hf.1, hf.2.2.2.2.2.1⟩ rfl hS7 hS_src
              hforbP hban7 hban13 hleaf61 hp hc hcN ⟨u, hu⟩
              (fun q hqp hq2 hqN hqd => hgp ▸ (hg p).2.2.2 q hqp hq2 hqN hqd)
              26 u hupos hult (by rw [hu, Nat.mul_div_cancel_left _ (by omega)])
          have hcall := hall t htlt
          have hcond : ¬ (u % c = 0 ∨ pmax < p ∨ (!pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p) = true ∨
              (!isPrimeK p) = true ∨ (!validU fixedBase forbP kL loTab c ban7 ban13 leaf61 26 u) = true) := by
            rw [hPel p hp, isPrimeK_of_prime pp, huv]
            simp only [Bool.not_true, Bool.false_eq_true, or_false]
            omega
          have hpeq2 : u * c - 1 = p := by rw [mul_comm, ← hu]; omega
          rw [hut, hpeq2] at hcall
          rw [if_neg hcond, decide_eq_true_eq] at hcall
          exact hcall
  let L := P.filter fun q => g q ∉ P
  have ge : ∀ {p}, p ∈ P → g p ≠ 1 → g p ∈ P := fun hp hn1 => by
    obtain ⟨hgp, hg2, hgN⟩ := (hg _).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN _ hp (hg _).1
  have hpbound : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, root.lookup q :=
    path_bound g root.lookup P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega)
      (fun p hp hgp => by
        have hgp7 := (hP _ hgp).2.1
        have hp7 := (hP _ hp).2.1
        have h2le := two_mul_le (hP _ hgp).1 (by omega) (hP _ hp).1 (by omega) (hg p).1
        omega)
      (fun p hp q hq hgp heq => by
        have cp := (hP _ hgp).1
        obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cp.ne_one
        exact hf.2.2.1 _ cp h2 hN p hp q hq (hg p).1 (heq.symm ▸ (hg q).1))
      (fun p hp => (hw_7_bnd p (hP p hp).2.1).1)
      (fun p hp hgp => hw_step p hp (g p) hgp rfl)
  have hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoEligK fixedBase forbP ban7 ban13 leaf61 ban11 p = true ∧
      isPrimeK p = true ∧ (ordCompl[2] (p + 1)).primeFactors ⊆ S := by
    intro p hpL
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hpL
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hpP
    have hg1 : g p = 1 := by by_contra hne; exact hnot (ge hpP hne)
    have hall := (hg p).2.1 hg1
    refine ⟨pp, h7, h6, h5, hpS, hforbL p hpP hall, hPel p hpP, isPrimeK_of_prime pp, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqd)
    have hqN := hall q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2))
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ p + 1 := hqd.trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact (Finset.mem_insert.mp hqN).resolve_left hq3
  have habund : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, root.lookup p) := by
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).erase 3
    let f : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
    have hST : S ⊆ T := fun r hr => by
      obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
      have r3 : r ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
        omega
      exact Finset.mem_erase.mpr ⟨r3, Finset.mem_erase.mpr ⟨r2,
        Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩⟩⟩
    have hTsdiff : T \ S = P := by
      ext p
      simp only [T, P, N, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_insert, not_or]
      tauto
    have hff : ∀ q : ℕ, 1 < q → f q = 1 + 1 / (q : ℚ) ^ n.factorization q := fun q hq => by
      have pq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      dsimp only [f]; field_simp; ring
    have hsameP : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
      obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
      have pe := simp_exp p hm h2 ho
      rw [hff p (Nat.prime_of_mem_primeFactors hm).one_lt, pe, pow_one]
    have hsameS : ∏ r ∈ S, f r = ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_congr rfl fun r hr => hff r (hS7 r hr).1.one_lt
    have hsplitT : ∏ p ∈ T, f p = (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hST, hTsdiff, hsameP, hsameS, mul_comm]
    have hexact : (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := by
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3,
          ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p)
      rw [Erdos1052H2R3.weight_R_eq hn h3]
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * (3 * 2 ^ (a - 1) / (1 + 2 ^ a))
      have ha1 : a = (a - 1) + 1 := by dsimp only [a]; omega
      have hpwr : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ, mul_comm]
      rw [hpwr]
      have hpos : (0 : ℚ) < 2 ^ (a - 1) := by positivity
      field_simp; ring
    have h2a : 1 + (1 : ℚ) / 2 ^ a ≤ 1 + (1 : ℚ) / 2 ^ 23 := by
      have : 23 ≤ a := ha23
      gcongr <;> norm_num
    have hSnn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := hexact
      _ = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
            (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
            (∏ p ∈ P, (1 + 1 / (p : ℚ))) := by rw [hsplitT]; ring
      _ ≤ _ := by gcongr
  refine ⟨L, hL_mem, fun p hp => ?_, hw_elig1, habund⟩
  have hp7 := (hL_mem p hp).2.1
  have hb := hw_7_bnd p hp7
  exact ⟨hw_elig1 p (hL_mem p hp).2.2.2.2.2.2.1, hb.2⟩

private theorem refuteK
    {n : ℕ} {S : Finset ℕ} {fixedBase forbP forbL skip : List ℕ}
    {kL loTab : ℕ} {allowT allowH ban7 ban13 leaf61 ban11 e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool}
    {root : WTree}
    (htab : checkWTreeK fixedBase forbP kL loTab ban7 ban13 leaf61 ban11 root root = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hnt : ¬ (S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79}))
    (hexp : ∀ r ∈ S, eMinK e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 r ≤ n.factorization r)
    (hfix_sub : fixedBase.toFinset ⊆ S)
    (hS_src : ∀ r ∈ S, r ∈ fixedBase ∨ (0 < kL ∧ loTab ≤ r ∧ r ≠ 13 ∧ (ban13 = true → r ≠ 103)))
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hban11 : ban11 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL)
    (hskip : ∀ r ∈ S, r ∉ skip)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (t : CaseTreeK)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (htree : checkTreeK allowT allowH fixedBase forbP ban7 ban13 leaf61 ban11 root.lookup forbL skip
      e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 fixed lo t = true) :
    (if allowH then (S = {11, 17, 19, 29, 79} ∨ S = {11, 17, 19, 41, 53} ∨
      S = {11, 17, 19, 79, 97} ∨ S = {11, 17, 19, 79, 83} ∨ S = {11, 17, 19, 23, 79}) else False) := by
  obtain ⟨L, hL_mem, hw_L, hw_elig, habund⟩ :=
    refuteK_core htab hn h3 hn5 ha23 hsimp hS hS7 hfix_sub hS_src
      hforbP hban7 hban13 hleaf61 hban11 hforbL
  exact checkTreeK_classify hn h3 ha23 hS hS7 hScard hnt hexp
    (fun p hp => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a8⟩ := hL_mem p hp
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩)
    hw_L hw_elig habund hskip t fixed rest lo hnd hdisj hunion hlo htree

private theorem refute5
    {n : ℕ} {S : Finset ℕ} {S_list forbP forbL : List ℕ}
    {ban7 ban13 leaf61 ban11 e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 : Bool}
    {root : WTree} {emPairs : List (ℕ × ℕ)}
    (htab : checkWTreeK S_list forbP 0 1000 ban7 ban13 leaf61 ban11 root root = true)
    (hleaf : checkLeaf5 S_list forbP ban7 ban13 leaf61 ban11 root.lookup forbL
      e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 S_list emPairs = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eMinK e11_4 e11_6 e17_8 e19_4 e19_8 e79_4 r ≤ n.factorization r)
    (hS_nd : S_list.Nodup)
    (hS_eq : S_list.toFinset = S)
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hban11 : ban11 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL) : False := by
  obtain ⟨L, hL_mem, hw_L, hw_elig, habund⟩ :=
    refuteK_core htab hn h3 hn5 ha23 hsimp hS hS7 (hS_eq ▸ Subset.rfl)
      (fun r hr => Or.inl (List.mem_toFinset.mp (hS_eq ▸ hr)))
      hforbP hban7 hban13 hleaf61 hban11 hforbL
  exact checkLeafGen_refutes hn h3 ha23 hS hS7 hScard hexp
    (fun p hp => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a7p, a8⟩ := hL_mem p hp
      exact ⟨a1, a2, a3, a4, a5, a6, by simp [a7, a7p], a8⟩)
    hw_L
    (fun p hp => hw_elig p (Bool.and_eq_true _ _ |>.mp hp).1)
    habund S_list ∅ 1000 (emPairs.map Prod.fst) hS_nd
    (Finset.disjoint_empty_right _) (by rw [hS_eq, Finset.union_empty])
    (fun _ h => nomatch h) hleaf


private theorem refute_Stage1
    {n : ℕ} {S : Finset ℕ} {Pmax : ℕ} {keys forbP forbL skip : List ℕ}
    {stopAllowed allowT ban7 ban13 leaf61 e11 e19 : Bool} {w : ℕ → ℚ}
    (hPmax : 7 ≤ Pmax)
    (hdef : ∀ p, p ∉ keys → w p = ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htab : checkTable forbP ban7 ban13 leaf61 Pmax keys w = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hnt : ¬ (S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79}))
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL)
    (hskip : ∀ r ∈ S, r ∉ skip)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (t : CaseTree)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (htree : checkTree stopAllowed allowT forbP ban7 ban13 w forbL skip e11 e19 fixed lo t = true) :
    (if stopAllowed then (11 ∈ S ∧ 17 ∈ S ∧ 19 ∈ S) else False) := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have hn0 := hn.2.ne'
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    have hmem := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem hmem)
  have hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    have ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := hsimp p hm h2 pe
    have h3ne : p ≠ 3 := fun h => ho (h ▸ Finset.mem_insert_self 3 S)
    have hmod : p % 3 ≠ 0 := fun h0 =>
      h3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p % 5 ≠ 4 := by
      intro m
      apply hn5
      exact Erdos1052H2R3.factor_dvd_n (d := 1) hn pp pn (by decide) (by decide)
        (by simp [pe]) (by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega)
    exact ⟨pp, by omega, by omega, pf, fun h => ho (Finset.mem_insert_of_mem h)⟩
  have hPel : ∀ p ∈ P, pseudoElig forbP ban7 ban13 p = true := fun p hp => by
    obtain ⟨pp, h7, h6, h5, _⟩ := hP p hp
    exact pseudoElig_of_prime pp h7 h6 h5 (hforbP p hp) (fun hb => hban7 hb p hp) (fun hb => hban13 hb p hp)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  have hkey_spec : ∀ c ∈ keys,
      (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1)) ∧
      (¬ (leaf61 = true ∧ c = 61) →
        (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c ∧
        ∀ t < Pmax / (6 * c) + 2,
          let u := 6 * t + 2
          let p := u * c - 1
          u % c ≠ 0 → p ≤ Pmax → pseudoElig forbP ban7 ban13 p = true →
          (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
    intro c hc
    simp only [checkTable, List.all_eq_true] at htab
    have h1 := htab c hc
    by_cases h61 : leaf61 = true ∧ c = 61
    · have hc61 : (leaf61 && c == 61) = true := by simp [h61]
      rw [if_pos hc61, decide_eq_true_eq] at h1
      rw [h61.2]
      have h2 := h1
      refine ⟨⟨h2.1, by norm_num at h2 ⊢; linarith [h2.2]⟩, fun h => (h ⟨h61.1, rfl⟩).elim⟩
    · have hnc61 : ¬ (leaf61 && c == 61) = true := by simp [h61]
      rw [if_neg hnc61] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
      refine ⟨⟨h1.1.1, h1.1.2.1⟩, fun _ => ⟨h1.1.2.2, fun t ht huc hple hpel => ?_⟩⟩
      have h2 := h1.2 t ht
      split_ifs at h2 with hcond
      · exfalso
        rcases hcond with h | h | h
        · exact huc h
        · omega
        · simp [hpel] at h
      · exact of_decide_eq_true h2
  have hw_elig_bnd : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp7 : 7 ≤ p := by
      simp only [pseudoElig, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1
    by_cases hk : p ∈ keys
    · exact (hkey_spec p hk).1
    · rw [hdef p hk]
      exact ⟨one_add_le_B (by omega), le_rfl⟩
  have hw_elig1 : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p := fun p hp => by
    have h1 := (hw_elig_bnd p hp).1
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hw_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hcd
    obtain ⟨pp, pb, pm, pf, _⟩ := hP p hp
    obtain ⟨cp, cb, cm, cf, _⟩ := hP c hc
    have hle := two_mul_le cp (by omega) pp (by omega) hcd
    by_cases hck : c ∈ keys
    · by_cases h61 : leaf61 = true ∧ c = 61
      · exfalso; exact hleaf61 h61.1 p hp (h61.2 ▸ hcd)
      · have hspec := (hkey_spec c hck).2 h61
        by_cases hbig : Pmax < p
        · have hwp := (hw_elig_bnd p (hPel p hp)).2
          have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by
            have h1 := B_anti (a := Pmax + 1) (b := p) (by omega) (by omega)
            have h2 : (((Pmax + 1 : ℕ) : ℚ) + 1) / (((Pmax + 1 : ℕ) : ℚ) - 1) =
                ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by push_cast; ring
            rwa [h2] at h1
          exact (mul_le_mul_of_nonneg_left (hwp.trans hanti) (by positivity)).trans hspec.1
        · obtain ⟨u, hu⟩ := hcd
          have um : u % 6 = 2 := by
            have eq := congrArg (fun x : ℕ => x % 6) hu
            change (p + 1) % 6 = (c * u) % 6 at eq
            rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
            simpa using eq.symm
          have hnsq : ¬ c * c ∣ p + 1 :=
            hf.2.2.2.2.2.1 c cp (by omega) (Finset.mem_filter.mp hc).2 p hp
          have huc : u % c ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            exact hnsq ⟨k, by rw [hu, hk]; ring⟩
          let t := u / 6
          have hut : 6 * t + 2 = u := by dsimp only [t]; omega
          have hpeq : (6 * t + 2) * c - 1 = p := by rw [hut, mul_comm, ← hu]; omega
          have htlt : t < Pmax / (6 * c) + 2 := by
            have hcpos : 0 < 6 * c := by omega
            have hle1 : t * (6 * c) ≤ Pmax + 1 := by nlinarith
            have hle2 : t ≤ (Pmax + 1) / (6 * c) := (Nat.le_div_iff_mul_le hcpos).mpr hle1
            have hle3 : (Pmax + 1) / (6 * c) ≤ Pmax / (6 * c) + 1 := by
              apply Nat.div_le_of_le_mul
              nlinarith [Nat.div_add_mod Pmax (6 * c), Nat.mod_lt Pmax hcpos]
            omega
          have hcall := hspec.2 t htlt (by rw [hut]; exact huc) (by omega) (hpeq.symm ▸ hPel p hp)
          rwa [hpeq] at hcall
    · rw [hdef c hck]
      have hwp := (hw_elig_bnd p (hPel p hp)).2
      exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans (B_step (by omega) hle)
  obtain ⟨g, hg⟩ := exists_child N
  let L := P.filter fun q => g q ∉ P
  have ge : ∀ {p}, p ∈ P → g p ≠ 1 → g p ∈ P := fun hp hn1 => by
    obtain ⟨hgp, hg2, hgN⟩ := (hg _).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN _ hp (hg _).1
  have hpbound : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, w q :=
    path_bound g w P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega)
      (fun p hp hgp => by
        have hgp7 := (hP _ hgp).2.1
        have hp7 := (hP _ hp).2.1
        have h2le := two_mul_le (hP _ hgp).1 (by omega) (hP _ hp).1 (by omega) (hg p).1
        omega)
      (fun p hp q hq hgp heq => by
        have cp := (hP _ hgp).1
        obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cp.ne_one
        exact hf.2.2.1 _ cp h2 hN p hp q hq (hg p).1 (heq.symm ▸ (hg q).1))
      (fun p hp => (hw_elig_bnd p (hPel p hp)).1)
      (fun p hp hgp => hw_step p hp (g p) hgp (hg p).1)
  have hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S := by
    intro p hpL
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hpL
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hpP
    have hg1 : g p = 1 := by by_contra hne; exact hnot (ge hpP hne)
    have hall := (hg p).2.1 hg1
    refine ⟨pp, h7, h6, h5, hpS, hforbL p hpP hall, hPel p hpP, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqd)
    have hqN := hall q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2))
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ p + 1 := hqd.trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact (Finset.mem_insert.mp hqN).resolve_left hq3
  have habund : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p) := by
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).erase 3
    let f : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
    have hST : S ⊆ T := fun r hr => by
      obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
      have r3 : r ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
        omega
      exact Finset.mem_erase.mpr ⟨r3, Finset.mem_erase.mpr ⟨r2,
        Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩⟩⟩
    have hTsdiff : T \ S = P := by
      ext p
      simp only [T, P, N, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_insert, not_or]
      tauto
    have hff : ∀ q : ℕ, 1 < q → f q = 1 + 1 / (q : ℚ) ^ n.factorization q := fun q hq => by
      have pq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      dsimp only [f]; field_simp; ring
    have hsameP : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
      obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
      have pe := simp_exp p hm h2 ho
      rw [hff p (Nat.prime_of_mem_primeFactors hm).one_lt, pe, pow_one]
    have hsameS : ∏ r ∈ S, f r = ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_congr rfl fun r hr => hff r (hS7 r hr).1.one_lt
    have hsplitT : ∏ p ∈ T, f p = (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hST, hTsdiff, hsameP, hsameS, mul_comm]
    have hexact : (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := by
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3,
          ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p)
      rw [Erdos1052H2R3.weight_R_eq hn h3]
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * (3 * 2 ^ (a - 1) / (1 + 2 ^ a))
      have ha1 : a = (a - 1) + 1 := by dsimp only [a]; omega
      have hpwr : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ, mul_comm]
      rw [hpwr]
      have hpos : (0 : ℚ) < 2 ^ (a - 1) := by positivity
      field_simp; ring
    have h2a : 1 + (1 : ℚ) / 2 ^ a ≤ 1 + (1 : ℚ) / 2 ^ 23 := by
      have : 23 ≤ a := ha23
      gcongr <;> norm_num
    have hSnn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := hexact
      _ = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
            (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
            (∏ p ∈ P, (1 + 1 / (p : ℚ))) := by rw [hsplitT]; ring
      _ ≤ _ := by gcongr
  have hw_L : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    ⟨hw_elig1 p (hL_mem p hp).2.2.2.2.2.2.1, (hw_elig_bnd p (hL_mem p hp).2.2.2.2.2.2.1).2⟩
  exact checkTree_classify hn h3 ha23 hS hS7 hScard hnt hexp hL_mem hw_L hw_elig1 habund hskip
    t fixed rest lo hnd hdisj hunion hlo htree

open CaseTree in
private def tree_t1 : CaseTree :=
  (B 11 (B 13 (B 17 (L [1,7,11,13,17,49]) (B 19 (L [1,7,11,13,19,49,77,91,121,133,143,169,209,247]) (L [1,7,11,13,49,77,91,121,143,169,343,539,637,847,1001,1183,1331,1573,1859,2197,2401,3773]))) (B 17 (B 19 (B 23 (L [1,7,11,17,19,23,49]) (B 29 (L [1,7,11,17,19,29,49]) (L [1,7,11,17,19,49,77,119,121,133,187,209,289,323,343,361,539,833,847,931,1309,1331,1463,2023,2057,2261,2299,2401,2527,3179,3553,3773,3971]))) (B 23 (L [1,7,11,17,23,49]) (B 29 (L [1,7,11,17,29,49]) (L [1,7,11,17,49,77,119,121,187,289,343,539,833,847])))) (B 19 (B 23 (L [1,7,11,19,23,49,77,121,133,161,209,253,343,361,437,529,539,847,931]) (B 29 (L [1,7,11,19,29,49,77,121,133,203,209]) (B 31 (L [1,7,11,19,31,49]) (B 37 (L [1,7,11,19,37,49]) (L [1,7,11,19,49,77,121,133,209,343,361,539,847,931]))))) (B 23 (B 29 (L [1,7,11,23,29,49]) (L [1,7,11,23,49])) (B 29 (L [1,7,11,29,49]) (B 31 (L [1,7,11]) (B 37 (L [1,7,11,37,49]) (L [1,7,11,49])))))))) (B 13 (B 17 (L [1,7,13,17,49,91,119,169,221,289,343,637,833,1183,1547,2023,2197,2401,2873,3757]) (B 19 (L [1,7,13,19,49,91,133,169,247,343,361,637,931,1183,1729,2197,2401,2527,3211]) (B 23 (L [1,7,13]) (L [1,7,13,49,91,169])))) (B 17 (B 19 (B 23 (L [1,7,17,19,23,49]) (B 29 (L [1,7,17,19,29,49]) (L [1,7,17,19,49,119,133,289,323,343,361,833,931]))) (B 23 (L [1,7,17,23,49,119,161]) (B 29 (L [1,7,17,29,49]) (L [1,7,17,49,119,289,343,833])))) (B 19 (B 23 (B 29 (L [1,7,19,23,29,49]) (L [1,7,19,23,49])) (B 29 (L [1,7,19,29,49]) (B 31 (L [1,7,19,31,49]) (B 37 (L [1,7,19,37,49]) (L [1,7,19,49,133]))))) (B 23 (B 29 (L [1,7]) (L [1,7,23,49])) (B 29 (L [1,7,29,49]) (B 31 (L [1,7]) (B 37 (L [1,7]) (L [1,7])))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t1 : checkTree false false [] false false w_1 [] [] false false [7] 11 tree_t1 = true := by decide +kernel

open CaseTree in
private def tree_t2 : CaseTree :=
  (B 11 (B 13 (B 17 (B 19 (B 23 (L [1,11,13,17,19,23,121,143,169,187,209,221,247,253,289,299,323,361,391,437,529]) (B 29 (L [1,11,13,17,19,29,121,143,169,187,209,221,247]) (B 31 (L [1,11,13,17,19,31]) (B 37 (L [1,11,13,17,19,37]) (B 41 (L [1,11,13,17,19,41,121,143,169,187,209,221,247]) (B 43 (L [1,11,13,17,19,43]) (B 47 (L [1,11,13,17,19,47,121,143,169,187,209,221,247]) (B 53 (L [1,11,13,17,19,53,121,143,169,187,209,221,247]) (B 59 (L [1,11,13,17,19,59]) (L [1,11,13,17,19,121,143,169,187,209,221,247,289,323,361,1331,1573,1859,2057,2197,2299,2431,2717,2873,3179,3211,3553,3757,3971])))))))))) (B 23 (L [1,11,13,17,23,121,143,169,187,221,253,289,299,391,529]) (B 29 (L [1,11,13,17,29]) (B 31 (L [1,11,13,17,31]) (B 37 (L [1,11,13,17,37]) (B 41 (L [1,11,13,17,41]) (L [1,11,13,17,121,143,169,187,221]))))))) (B 19 (B 23 (B 29 (L [1,11,13,19,23,29]) (L [1,11,13,19,23,121,143,169,209,247,253,299,361,437,529,1331,1573,1859,2197,2299,2717,2783,3211,3289,3887,3971])) (B 29 (L [1,11,13,19,29,121,143,169,209,247,319,361,377,551,841]) (B 31 (L [1,11,13,19,31]) (B 37 (L [1,11,13,19,37]) (B 41 (L [1,11,13,19,41,121,143,169,209,247]) (B 43 (L [1,11,13,19,43]) (B 47 (L [1,11,13,19,47]) (L [1,11,13,19,121,143,169,209,247,361,1331,1573,1859,2197,2299,2717,3211,3971,4693,6859,14641,17303,20449,24167,25289,28561,29887,35321,41743,43681,51623])))))))) (B 23 (B 29 (L [1,11,13,23,29]) (L [1,11,13,23,121,143,169,253,299,529])) (B 29 (L [1,11,13,29,121,143,169,319,377,841]) (B 31 (L [1,11,13]) (B 37 (L [1,11,13,37]) (B 41 (L [1,11,13]) (L [1,11,13])))))))) (B 17 (B 19 (B 23 (B 29 (L [1,11,17,19,23,29]) (B 31 (L [1,11,17,19,23,31]) (B 37 (L [1,11,17,19,23,37]) (L [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529])))) (B 29 (B 31 (L [1,11,17,19,29,31]) (B 37 (L [1,11,17,19,29,37]) (L [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841]))) (B 31 (L [1,11,17,19,31]) (B 37 (L [1,11,17,19,37]) (B 41 (L [1,11,17,19,41,121,187,209,289,323,361,451,697,779]) (B 43 (L [1,11,17,19,43]) (B 47 (L [1,11,17,19,47]) (B 53 (L [1,11,17,19,53]) (B 59 (L [1,11,17,19,59]) (L [1,11,17,19,121,187,209,289,323,361])))))))))) (B 23 (B 29 (L [1,11,17,23,29]) (B 31 (L [1,11,17,23,31]) (L [1,11,17,23,121,187,253,289,391,529]))) (B 29 (L [1,11,17,29,121,187,289,319,493,841,1331,2057,3179,3509,4913,5423,8381,9251,14297,14641]) (B 31 (L [1,11,17,31]) (B 37 (L [1,11,17,37]) (B 41 (L [1,11,17,41]) (L [1,11,17,121,187]))))))) (B 19 (B 23 (B 29 (L [1,11,19,23,29,121,209]) (B 31 (L [1,11,19,23,31]) (B 37 (L [1,11,19,23,37]) (L [1,11,19,23,121,209,253,361,437,529,1331,2299,2783,3971,4807,5819,6859,8303,10051,12167,14641,25289,30613,43681,52877])))) (B 29 (B 31 (L [1,11,19,29,31]) (B 37 (L [1,11,19,29,37]) (L [1,11,19,29,121,209,319,361,551,841]))) (B 31 (L [1,11,19,31]) (B 37 (L [1,11,19,37]) (B 41 (L [1,11,19,41,121,209]) (B 43 (L [1,11,19,43]) (B 47 (L [1,11,19,47]) (B 53 (L [1,11,19,53]) (L [1,11,19,121,209]))))))))) (B 23 (B 29 (L [1,11,23,29]) (B 31 (L [1,11,23,31]) (B 37 (L [1,11,23,37]) (L [1,11,23])))) (B 29 (B 31 (L [1,11]) (B 37 (L [1,11,29,37]) (L [1,11,29]))) (B 31 (L [1,11,31]) (B 37 (L [1,11,37]) (B 41 (L [1,11]) (L [1,11,121]))))))))) (B 13 (B 17 (B 19 (B 23 (L [1,13,17,19,23,169,221,247,289,299,323,361,391,437,529]) (B 29 (L [1,13,17,19,29]) (B 31 (L [1,13,17,19,31]) (B 37 (L [1,13,17,19,37]) (B 41 (L [1,13,17,19,41]) (L [1,13,17,19,169,221,247])))))) (B 23 (B 29 (L [1,13,17,23,29]) (L [1,13,17,23])) (B 29 (L [1,13,17,29]) (B 31 (L [1,13]) (B 37 (L [1,13,17,37]) (L [1,13,17])))))) (B 19 (B 23 (B 29 (L [1,13,19,23,29]) (B 31 (L [1,13,19,23,31]) (L [1,13,19,23,169,247,299,361,437,529]))) (B 29 (B 31 (L [1,13,19,29,31]) (L [1,13,19,29,169,247,361,377,551,841])) (B 31 (L [1,13,19,31]) (B 37 (L [1,13,19,37]) (B 41 (L [1,13,19,41]) (L [1,13,19,169,247,361,2197,3211])))))) (B 23 (B 29 (L [1,13,23,29]) (B 31 (L [1,13]) (L [1,13,23]))) (B 29 (L [1,13,29,169,377,841]) (B 31 (L [1,13]) (B 37 (L [1,13,37]) (L [1,13,169]))))))) (B 17 (B 19 (B 23 (B 29 (L [1,17,19,23,29]) (B 31 (L [1,17,19,23,31]) (B 37 (L [1,17,19,23,37]) (L [1,17,19,23])))) (B 29 (B 31 (L [1,17,19,29,31]) (L [1,17,19,29,289,323,361,493,551,841,4913,5491,6137,6859,8381,9367,10469,14297])) (B 31 (L [1,17,19,31]) (B 37 (L [1,17,19,37]) (B 41 (L [1,17,19,41]) (B 43 (L [1,17,19,43]) (L [1,17,19,289,323,361]))))))) (B 23 (B 29 (L [1,17,23,29]) (B 31 (L [1,17,23,31]) (L [1,17,23]))) (B 29 (B 31 (L [1]) (L [1,17,29])) (B 31 (L [1,17,31]) (B 37 (L [1,17,37]) (B 41 (L [1]) (L [1,17]))))))) (B 19 (B 23 (B 29 (L [1,19,23,29]) (B 31 (L [1,19,23,31]) (B 37 (L [1,19,23,37]) (L [1,19,23,361,437,529])))) (B 29 (B 31 (L [1,19,29,31]) (B 37 (L [1,19,29,37]) (L [1,19,29]))) (B 31 (L [1,19,31]) (B 37 (L [1,19,37]) (B 41 (L [1,19,41]) (B 43 (L [1,19,43]) (B 47 (L [1,19,47]) (L [1,19])))))))) (B 23 (B 29 (L [1,23,29]) (B 31 (L [1]) (B 37 (L [1,23,37]) (L [1,23])))) (B 29 (B 31 (L [1]) (B 37 (L [1]) (L [1]))) (B 31 (L [1,31]) (B 37 (L [1,37]) (B 41 (L [1]) (L [1]))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t2 : checkTree false false [13] false false w_2 [] [] false false [] 11 tree_t2 = true := by decide +kernel

open CaseTree in
private def tree_tb_no43 : CaseTree :=
  (B 17 (B 19 (B 23 (B 29 (L [1,11,17,19,23,29,121,187,209,253,289,319,323,361,391,437,493,529,551,667,841]) (B 31 (L [1,11,17,19,23,31]) (B 37 (L [1,11,17,19,23,37]) (B 41 (L [1,11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779,943]) (B 43 (L [1,11,17,19,23,43,121,187,209,253,289,323,361,391,437,473,529,731,817,989]) (B 47 (L [1,11,17,19,23,47,121,187,209,253,289,323,361,391,437,517,529,799,893]) (B 53 (L [1,11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583,901]) (B 59 (L [1,11,17,19,23,59,121,187,209,253,289,323,361,391,437,529,649]) (B 61 (L [1,11,17,19,23,61,121,187,209,253,289,323,361,391,437,529,671]) (B 67 (L [1,11,17,19,23,67,121,187,209]) (B 71 (L [1,11,17,19,23,71,121,187,209,253,289,323,361,391,437,529,781]) (B 73 (L [1,11,17,19,23,73,121,187,209,253,289,323,361,391,437,529,803]) (B 79 (L [1,11,17,19,23,79,121,187,209,253,289,323,361,391,437,529,869,1331,1343,1501,1817,2057,2299,2783,3179,3553,3971]) (B 83 (L [1,11,17,19,23,83,121,187,209,253,289,323,361,391,437,529,913]) (B 89 (L [1,11,17,19,23,89,121,187,209,253,289,323,361,391,437,529,979]) (B 97 (L [1,11,17,19,23,97,121,187,209,253,289,323,361,391,437,529]) (L [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,10051,12167,14641,22627,25289,30613,34969,39083,43681,47311,52877,54043]))))))))))))))))) (B 29 (B 31 (L [1,11,17,19,29,31]) (B 37 (L [1,11,17,19,29,37]) (B 41 (L [1,11,17,19,29,41,121,187,209,289,319,323,361,451,493,551,697,779,841]) (B 43 (L [1,11,17,19,29,43,121,187,209,289,319,323,361,473,493,551,731,817,841]) (B 47 (L [1,11,17,19,29,47,121,187,209,289,319,323,361,493,517,551,799,841,893]) (B 53 (L [1,11,17,19,29,53,121,187,209,289,319,323,361,493,551,583,841,901]) (B 59 (L [1,11,17,19,29,59,121,187,209,289,319,323,361,493,551,649,841]) (B 61 (L [1,11,17,19,29,61,121,187,209,289,319,323,361,493,551,671,841]) (B 67 (L [1,11,17,19,29,67,121,187,209]) (B 71 (L [1,11,17,19,29,71,121,187,209,289,319,323,361,493,551,781,841]) (B 73 (L [1,11,17,19,29,73,121,187,209,289,319,323,361,493,551,803,841]) (B 79 (L [1,11,17,19,29,79,121,187,209,289,319,323,361,493,551,841,869,1331,1343,1501,2057,2291,2299,3179,3509,3553,3971]) (B 83 (L [1,11,17,19,29,83,121,187,209,289,319,323,361,493,551,841,913]) (B 89 (L [1,11,17,19,29,89,121,187,209,289,319,323,361,493,551,841,979]) (B 97 (L [1,11,17,19,29,97,121,187,209,289,319,323,361,493,551,841]) (L [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469,14297,14641])))))))))))))))) (B 31 (B 37 (L [1,11,17,19,31,37]) (L [1,11,17,19,31,121,187,209,289,323,341,361,527,589,961])) (B 37 (L [1,11,17,19,37,121,187,209,289,323,361,407,629,703]) (B 41 (B 43 (L [1,11,17,19,41,43,121,187,209,289,323,361,451,473,697,731,779,817]) (B 47 (L [1,11,17,19,41,47,121,187,209,289,323,361,451,517,697,779,799,893]) (B 53 (L [1,11,17,19,41,53,121,187,209,289,323,361,451,583,697,779,901,1007,1331,1681,2057,2173,2299,2809,3179,3553,3971]) (B 59 (L [1,11,17,19,41,59,121,187,209,289,323,361,451,649,697,779]) (B 61 (L [1,11,17,19,41,61,121,187,209,289,323,361,451,671,697,779]) (B 67 (L [1,11,17,19,41,67,121,187,209]) (B 71 (L [1,11,17,19,41,71,121,187,209,289,323,361,451,697,779,781]) (B 73 (L [1,11,17,19,41,73,121,187,209,289,323,361,451,697,779,803]) (B 79 T (B 83 (L [1,11,17,19,41,83,121,187,209,289,323,361,451,697,779,913]) (B 89 (L [1,11,17,19,41,89,121,187,209,289,323,361,451,697,779,979]) (B 97 (L [1,11,17,19,41,97,121,187,209,289,323,361,451,697,779]) (B 101 (L [1,11,17,19,41,101,121,187,209]) (B 103 (L [1,11,17,19,41,103,121,187,209,289,323,361,451,697,779]) (B 107 (L [1,11,17,19,41,107,121,187,209]) (L [1,11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243,14641,14801,18491,22627,25289,28577,31939,34969,39083,43681,54043,54571])))))))))))))))) (B 43 (B 47 (L [1,11,17,19,43,47,121,187,209]) (B 53 (L [1,11,17,19,43,53,121,187,209,289,323,361,473,583,731,817,901]) (B 59 (L [1,11,17,19,43,59,121,187,209]) (B 61 (L [1,11,17,19,43,61,121,187,209]) (B 67 (L [1,11,17,19,43,67,121,187,209]) (B 71 (L [1,11,17,19,43,71,121,187,209]) (L [1,11,17,19,43,121,187,209,289,323,361,473,731,817,1331,1849,2057,2299,3179,3553,3971,4913,5203,5491,6137,6859,8041,8987,12427,13889,14641]))))))) (B 47 (B 53 (L [1,11,17,19,47,53,121,187,209,289,323,361,517,583,799,893,901]) (B 59 (L [1,11,17,19,47,59,121,187,209]) (B 61 (L [1,11,17,19,47,61,121,187,209]) (B 67 (L [1,11,17,19,47,67,121,187,209]) (B 71 (L [1,11,17,19,47,71,121,187,209]) (B 73 (L [1,11,17,19,47,73,121,187,209]) (B 79 (L [1,11,17,19,47,79,121,187,209,289,323,361,517,799,869,893]) (B 83 (L [1,11,17,19,47,83,121,187,209,289,323,361,517,799,893,913]) (B 89 (L [1,11,17,19,47,89,121,187,209]) (L [1,11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823,13583,14641])))))))))) (B 53 (B 59 (L [1,11,17,19,53,59,121,187,209,289,323,361,583,649,901]) (B 61 (L [1,11,17,19,53,61,121,187,209,289,323,361,583,671,901]) (B 67 (L [1,11,17,19,53,67,121,187,209]) (B 71 (L [1,11,17,19,53,71,121,187,209,289,323,361,583,781,901]) (B 73 (L [1,11,17,19,53,73,121,187,209]) (B 79 T (B 83 (L [1,11,17,19,53,83,121,187,209,289,323,361,583,901,913]) (B 89 (L [1,11,17,19,53,89,121,187,209]) (B 97 (L [1,11,17,19,53,97,121,187,209,289,323,361,583,901]) (B 101 (L [1,11,17,19,53,101,121,187,209]) (B 103 (L [1,11,17,19,53,103,121,187,209]) (B 107 (L [1,11,17,19,53,107,121,187,209]) (B 109 (L [1,11,17,19,53,109,121,187,209]) (B 113 (L [1,11,17,19,53,113,121,187,209]) (L [1,11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,11077,14641]))))))))))))))) (B 59 (B 61 (L [1,11,17,19,59,61,121,187,209]) (B 67 (L [1,11,17,19,59,67,121,187,209]) (B 71 (L [1,11,17,19,59,71,121,187,209]) (B 73 (L [1,11,17,19,59,73,121,187,209]) (L [1,11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331,14641]))))) (B 61 (B 67 (L [1,11,17,19,61,67,121,187,209]) (B 71 (L [1,11,17,19,61,71,121,187,209]) (B 73 (L [1,11,17,19,61,73,121,187,209]) (B 79 (L [1,11,17,19,61,79,121,187,209,289,323,361,671,869]) (L [1,11,17,19,61,121,187,209,289,323,361,671,1037,1159,1331,2057,2299,3179,3553,3721,3971,4913,5491,6137,6859,7381,11407,12749,14641]))))) (B 67 (L [1,11,17,19,67,121,187,209]) (B 71 (B 73 (L [1,11,17,19,71,73,121,187,209]) (B 79 (L [1,11,17,19,71,79,121,187,209,289,323,361,781,869]) (L [1,11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277,14641,14839]))) (B 73 (L [1,11,17,19,73,121,187,209,289,323,361,803,1241,1331,1387,2057,2299,3179,3553,3971]) (B 79 (B 83 (L [1,11,17,19,79,83,121,187,209,289,323,361,869,913,1331,1343,1411,1501,1577,2057,2299,3179,3553,3971]) (B 89 (L [1,11,17,19,79,89,121,187,209,289,323,361,869,979]) (B 97 (L [1,11,17,19,79,97,121,187,209,289,323,361,869,1067,1331,1343,1501,1649,1843,2057,2299,3179,3553,3971]) (B 101 (L [1,11,17,19,79,101,121,187,209]) (B 103 (L [1,11,17,19,79,103,121,187,209]) (B 107 (L [1,11,17,19,79,107,121,187,209]) (B 109 (L [1,11,17,19,79,109,121,187,209]) (B 113 (L [1,11,17,19,79,113,121,187,209]) (B 127 (L [1,11,17,19,79,121,127,187,209]) (B 131 (L [1,11,17,19,79,121,131,187,209,289,323,361,869]) (B 137 (L [1,11,17,19,79,121,137,187,209,289,323,361,869]) (L [1,11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559,14641,14773,16511,22627,22831,25289,25517,28519,34969,39083,43681,54043])))))))))))) (B 83 (B 89 (L [1,11,17,19,83,89,121,187,209]) (B 97 (L [1,11,17,19,83,97,121,187,209,289,323,361,913]) (L [1,11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057,2299,3179,3553,3971,4913,5491,6137,6859,6889,10043,14641]))) (B 89 (L [1,11,17,19,89,121,187,209,289,323,361,979]) (B 97 (L [1,11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843,2057,2299,3179,3553,3971]) (B 101 (L [1,11,17,19,101,121,187,209]) (B 103 (L [1,11,17,19,103,121,187,209,289,323,361]) (B 107 (L [1,11,17,19,107,121,187,209]) (B 109 (L [1,11,17,19,109,121,187,209]) (B 113 (L [1,11,17,19,113,121,187,209]) (B 127 (L [1,11,17,19,121,127,187,209]) (L [1,11,17,19,121,187,209,289,323,361,1331,2057,2299,3179,3553,3971,4913,5491,6137,6859,14641])))))))))))))))))))))))) (B 23 (B 29 (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841]) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851]) (B 41 (L [1,11,17,23,41,121,187]) (B 43 (L [1,11,17,23,43]) (L [1,11,17,23,121,187,253,289,391,529])))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187]) (B 41 (L [1,11,17,29,41]) (B 43 (L [1,11,17,29,43]) (L [1,11,17,29,121,187,289,319,493,841]))))) (B 31 (L [1,11,17,31,121,187,289,341,527,961]) (B 37 (B 41 (L [1,11,17,37,41,121,187]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47]) (B 53 (L [1,11,17,37,53]) (L [1,11,17,37,121,187]))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47]) (L [1,11,17,41,121,187,289,451,697]))) (B 43 (L [1,11,17,43,121,187]) (B 47 (L [1,11,17,47,121,187]) (B 53 (L [1,11,17,53,121,187]) (B 59 (L [1,11,17,59]) (L [1,11,17,121,187]))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841])))) (B 31 (L [1,11,19,23,31,121,209]) (B 37 (L [1,11,19,23,37]) (B 41 (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971,4807,4961,5819,6859,8303,8569,10051,10373,12167,14641,14801,17917,18491,21689,25289,30613,31939,38663,43681,52877,54571]) (B 43 (L [1,11,19,23,43,121,209,253,361,437,473,529,817,989]) (B 47 (L [1,11,19,23,47,121,209,253,361,437,517,529,893]) (B 53 (L [1,11,19,23,53,121,209,253,361,437,529,583]) (B 59 (L [1,11,19,23,59,121,209]) (B 61 (L [1,11,19,23,61,121,209]) (B 67 (L [1,11,19,23,67,121,209]) (L [1,11,19,23,121,209,253,361,437,529]))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209]) (B 37 (L [1,11,19,29,37]) (B 41 (B 43 (L [1,11,19,29,41,43]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841,1189,1331,1681,2299,3509,3971])) (B 43 (L [1,11,19,29,43,121,209,319,361,473,551,817,841]) (B 47 (L [1,11,19,29,47,121,209,319,361,517,551,841,893]) (B 53 (L [1,11,19,29,53,121,209,319,361,551,583,841]) (B 59 (L [1,11,19,29,59]) (B 61 (L [1,11,19,29,61,121,209]) (B 67 (L [1,11,19,29,67,121,209]) (L [1,11,19,29,121,209,319,361,551,841])))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41]) (L [1,11,19,31,121,209,341,361,589,961]))) (B 37 (B 41 (L [1,11,19,37,41]) (L [1,11,19,37,121,209,361,407,703,1331,1369,2299,3971])) (B 41 (B 43 (L [1,11,19,41,43,121,209,361,451,473,779,817]) (B 47 (L [1,11,19,41,47,121,209,361,451,517,779,893]) (B 53 (L [1,11,19,41,53,121,209,361,451,583,779]) (B 59 (L [1,11,19,41,59]) (B 61 (L [1,11,19,41,61,121,209]) (B 67 (L [1,11,19,41,67,121,209]) (L [1,11,19,41,121,209,361,451,779,1331,1681,2299,3971,4961,6859,8569,14641,14801]))))))) (B 43 (B 47 (L [1,11,19,43,47,121,209]) (B 53 (L [1,11,19,43,53,121,209]) (B 59 (L [1,11,19,43,59]) (L [1,11,19,43,121,209,361,473,817])))) (B 47 (B 53 (L [1,11,19,47,53,121,209]) (B 59 (L [1,11,19,47,59]) (B 61 (L [1,11,19,47,61,121,209]) (L [1,11,19,47,121,209,361,517,893,1331,2209,2299,3971,5687,6859,9823,14641])))) (B 53 (B 59 (L [1,11,19,53,59]) (B 61 (L [1,11,19,53,61,121,209]) (B 67 (L [1,11,19,53,67,121,209]) (L [1,11,19,53,121,209,361,583,1007,1331,2299,2809,3971])))) (B 59 (L [1,11,19,59,121,209,361,649,1121,1331,2299,3481,3971]) (B 61 (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971]) (B 67 (L [1,11,19,67,121,209]) (B 71 (L [1,11,19,71,121,209]) (B 73 (L [1,11,19,73,121,209]) (B 79 (L [1,11,19,79,121,209,361,869]) (B 83 (L [1,11,19,83,121,209]) (L [1,11,19,121,209,361,1331,2299,3971])))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37]) (L [1,11,23,29,121,253,319,529,667,841]))) (B 31 (L [1,11,23,31]) (B 37 (L [1,11,23,37,121,253,407,529,851]) (B 41 (L [1,11,23,41]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47]) (L [1,11,23,121,253,529]))))))) (B 29 (B 31 (L [1,11,29,31]) (B 37 (L [1,11,29,37,121,319,407,841]) (B 41 (L [1,11,29,41]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (L [1,11,29,121])))))) (B 31 (B 37 (L [1,11,31,37]) (L [1,11,31,121])) (B 37 (B 41 (L [1,11,37,41]) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47]) (B 53 (L [1,11,37,53]) (L [1,11,37]))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (L [1,11,41,121]))) (B 43 (L [1,11,43,121,473]) (B 47 (L [1,11,47]) (B 53 (L [1,11]) (B 59 (L [1,11]) (L [1,11]))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_no43 : checkTree false true [] true false w_b [43] [13] false false [11] 17 tree_tb_no43 = true := by decide +kernel

open CaseTree in
private def tree_tb_no61 : CaseTree :=
  (B 17 (B 19 S111719 (B 23 (B 29 (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841]) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851]) (B 41 (L [1,11,17,23,41,121,187,253,289,391,451,529,697,943]) (B 43 (L [1,11,17,23,43]) (B 47 (L [1,11,17,23,47]) (L [1,11,17,23,121,187,253,289,391,529,1331,2057,2783,3179,4301,4913,5819,6647,8993,12167,14641,22627,30613,34969,47311,54043]))))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187,289,319,407,493,629,841]) (B 41 (L [1,11,17,29,41,121,187]) (B 43 (L [1,11,17,29,43]) (B 47 (L [1,11,17,29,47]) (B 53 (L [1,11,17,29,53]) (L [1,11,17,29,121,187,289,319,493,841]))))))) (B 31 (B 37 (L [1,11,17,31,37]) (L [1,11,17,31,121,187])) (B 37 (B 41 (L [1,11,17,37,41,121,187]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47]) (B 53 (L [1,11,17,37,53]) (B 59 (L [1,11,17,37,59]) (L [1,11,17,37,121,187])))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47]) (B 53 (L [1,11,17,41,53]) (L [1,11,17,41,121,187,289,451,697])))) (B 43 (L [1,11,17,43]) (B 47 (L [1,11,17,47,121,187,289,517,799,1331,2057,2209,3179]) (B 53 (L [1,11,17,53,121,187]) (B 59 (L [1,11,17,59]) (B 61 (L [1,11,17,61,121,187]) (B 67 (L [1,11,17]) (L [1,11,17,121,187]))))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209,253,319,361,437,451,529,551,667,779,841,943]) (B 43 (L [1,11,19,23,29,43]) (B 47 (L [1,11,19,23,29,47,121,209]) (B 53 (L [1,11,19,23,29,53,121,209,253,319,361,437,529,551,583,667,841]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841]))))))) (B 31 (L [1,11,19,23,31,121,209,253,341,361,437,529,589,713,961]) (B 37 (L [1,11,19,23,37,121,209]) (B 41 (B 43 (L [1,11,19,23,41,43]) (B 47 (L [1,11,19,23,41,47,121,209]) (B 53 (L [1,11,19,23,41,53,121,209]) (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971,4807,4961,5819,6859,8303,8569,10051,10373,12167,14641,14801])))) (B 43 (L [1,11,19,23,43]) (B 47 (L [1,11,19,23,47,121,209,253,361,437,517,529,893,1081,1331,2209,2299,2783,3971,4807,5687,5819,6859,8303,9823,10051,11891,12167,14641]) (B 53 (L [1,11,19,23,53,121,209,253,361,437,529,583,1007,1219,1331,2299,2783,2809,3971,4807,5819,6413,6859,8303,10051,11077,12167,13409,14641]) (B 59 (L [1,11,19,23,59,121,209,253,361,437,529,649]) (B 61 (L [1,11,19,23,61,121,209,253,361,437,529,671]) (B 67 (L [1,11,19,23,67,121,209]) (B 71 (L [1,11,19,23,71,121,209,253,361,437,529,781]) (B 73 (L [1,11,19,23,73,121,209]) (B 79 (L [1,11,19,23,79,121,209,253,361,437,529,869]) (L [1,11,19,23,121,209,253,361,437,529,1331,2299,2783,3971])))))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209]) (B 37 (L [1,11,19,29,37,121,209]) (B 41 (B 43 (L [1,11,19,29,41,43]) (B 47 (L [1,11,19,29,41,47]) (B 53 (L [1,11,19,29,41,53,121,209]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841,1189,1331,1681,2299,3509,3971,4961,6061,6859,8569,9251,10469,13079,14641,14801,15979,18491,22591,24389,25289,31939,34481,38599,43681,48749,54571])))) (B 43 (L [1,11,19,29,43]) (B 47 (L [1,11,19,29,47,121,209,319,361,517,551,841,893,1331,1363,2209,2299,3509,3971]) (B 53 (L [1,11,19,29,53,121,209,319,361,551,583,841,1007,1331,1537,2299,2809,3509,3971]) (B 59 (L [1,11,19,29,59,121,209]) (B 61 (L [1,11,19,29,61,121,209,319,361,551,671,841]) (B 67 (L [1,11,19,29,67,121,209]) (B 71 (L [1,11,19,29,71,121,209]) (B 73 (L [1,11,19,29,73,121,209]) (B 79 (L [1,11,19,29,79,121,209,319,361,551,841,869]) (L [1,11,19,29,121,209,319,361,551,841]))))))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41]) (B 43 (L [1,11,19,31,43]) (L [1,11,19,31,121,209,341,361,589,961])))) (B 37 (B 41 (L [1,11,19,37,41]) (B 43 (L [1,11,19,37,43]) (B 47 (L [1,11,19,37,47]) (L [1,11,19,37,121,209,361,407,703])))) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (B 53 (L [1,11,19,41,47,53]) (L [1,11,19,41,47,121,209,361,451,517,779,893])) (B 53 (B 59 (L [1,11,19,41,53,59]) (L [1,11,19,41,53,121,209,361,451,583,779])) (B 59 (L [1,11,19,41,59,121,209]) (B 61 (L [1,11,19,41,61,121,209,361,451,671,779]) (B 67 (L [1,11,19,41,67,121,209]) (B 71 (L [1,11,19,41,71,121,209]) (B 73 (L [1,11,19,41,73,121,209]) (B 79 (L [1,11,19,41,79,121,209,361,451,779,869]) (B 83 (L [1,11,19,41,83,121,209]) (L [1,11,19,41,121,209,361,451,779]))))))))))) (B 43 (B 47 (L [1,11,19,43,47]) (L [1,11,19,43,121,209,361,473,817])) (B 47 (B 53 (L [1,11,19,47,53,121,209,361,517,583,893]) (B 59 (L [1,11,19,47,59,121,209]) (B 61 (L [1,11,19,47,61,121,209]) (B 67 (L [1,11,19,47,67,121,209]) (B 71 (L [1,11,19,47,71,121,209]) (B 73 (L [1,11,19,47,73,121,209]) (L [1,11,19,47,121,209,361,517,893,1331,2209,2299,3971]))))))) (B 53 (B 59 (L [1,11,19,53,59,121,209]) (B 61 (L [1,11,19,53,61,121,209]) (B 67 (L [1,11,19,53,67,121,209]) (B 71 (L [1,11,19,53,71,121,209]) (B 73 (L [1,11,19,53,73,121,209]) (B 79 (L [1,11,19,53,79,121,209,361,583,869]) (L [1,11,19,53,121,209,361,583,1007,1331,2299,2809,3971,6413,6859,11077,14641]))))))) (B 59 (B 61 (L [1,11,19,59,61,121,209]) (B 67 (L [1,11,19,59,67,121,209]) (B 71 (L [1,11,19,59,71,121,209]) (L [1,11,19,59,121,209,361,649])))) (B 61 (B 67 (L [1,11,19,61,67,121,209]) (B 71 (L [1,11,19,61,71,121,209]) (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971,6859,7381,12749,14641,22021,25289,40931,43681]))) (B 67 (L [1,11,19,67,121,209,361,737,1273,1331,2299,3971]) (B 71 (L [1,11,19,71,121,209,361,781,1331,1349,2299,3971,5041,6859,8591,14641,14839]) (B 73 (L [1,11,19,73,121,209,361,803]) (B 79 (B 83 (L [1,11,19,79,83,121,209]) (B 89 (L [1,11,19,79,89,121,209]) (L [1,11,19,79,121,209,361,869,1331,1501,2299,3971,6241,6859,9559,14641]))) (B 83 (L [1,11,19,83,121,209,361,913]) (B 89 (L [1,11,19,89,121,209]) (B 97 (L [1,11,19,97,121,209]) (L [1,11,19,121,209,361])))))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37]) (L [1,11,23,29,121,253,319,529,667,841]))) (B 31 (L [1,11,23,31]) (B 37 (B 41 (L [1,11,23,37,41]) (L [1,11,23,37,121,253,407,529,851])) (B 41 (L [1,11,23,41,121,253,451,529,943]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47]) (B 53 (L [1,11,23,53]) (L [1,11,23,121])))))))) (B 29 (B 31 (L [1,11,29,31]) (B 37 (B 41 (L [1,11,29,37,41]) (L [1,11,29,37,121,319,407,841])) (B 41 (L [1,11,29,41,121]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (B 53 (L [1,11,29,53]) (L [1,11,29,121]))))))) (B 31 (B 37 (L [1,11,31,37]) (L [1,11,31,121,341,961])) (B 37 (B 41 (L [1,11,37,41,121,407,451]) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47]) (B 53 (L [1,11,37,53]) (L [1,11,37,121,407,1331,1369]))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (B 53 (L [1,11]) (L [1,11,41,121])))) (B 43 (L [1,11,43]) (B 47 (L [1,11,47,121,517,1331,2209]) (B 53 (L [1,11,53]) (B 59 (L [1,11]) (L [1,11,121]))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_no61 : checkTree true false [61] true false w_b_no61 [] [13] false false [11] 17 tree_tb_no61 = true := by decide +kernel

open CaseTree in
private def tree_tb_181b : CaseTree :=
  (B 17 S111719 (B 23 (B 29 (L [1,11,19,23,29,121,181,209]) (B 31 (L [1,11,19,23,31]) (B 37 (L [1,11,19,23,37]) (B 41 (L [1,11,19,23,41,121,181,209]) (B 43 (L [1,11,19,23,43]) (B 47 (L [1,11,19,23,47,121,181,209]) (B 53 (L [1,11,19,23,53,121,181,209]) (L [1,11,19,23,121,181,209,253,361,437,529,1331,1991,2299,2783,3439,3971])))))))) (B 29 (B 31 (L [1,11,19,29,31]) (B 37 (L [1,11,19,29,37]) (B 41 (L [1,11,19,29,41,121,181,209]) (B 43 (L [1,11,19,29,43]) (B 47 (L [1,11,19,29,47,121,181,209]) (B 53 (L [1,11,19,29,53,121,181,209]) (L [1,11,19,29,121,181,209,319,361,551,841,1331,1991,2299,3439,3509,3971]))))))) (B 31 (L [1,11,19,31,121,181,209]) (B 37 (L [1,11,19,37,121,181,209]) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (L [1,11,19,41,47,121,181,209]) (B 53 (L [1,11,19,41,53,121,181,209]) (B 59 (L [1,11,19,41,59,121,181,209]) (L [1,11,19,41,121,181,209,361,451,779]))))) (B 43 (L [1,11,19,43,121,181,209]) (B 47 (L [1,11,19,47,121,181,209,361,517,893,1331,1991,2209,2299,3439,3971,5687,6859,8507,9823,14641,16967,21901,24299,25289,32761,37829,41971,43681]) (B 53 (L [1,11,19,53,121,181,209,361,583,1007,1331,1991,2299,2809,3439,3971,6413,6859,9593,11077,14641,19133,21901,25289,30899,32761,37829,43681,53371]) (B 59 (L [1,11,19,59,121,181,209]) (B 61 (L [1,11,19,61,121,181,209]) (B 67 (L [1,11,19,67,121,181,209]) (B 71 (L [1,11,19,71,121,181,209]) (B 73 (L [1,11,19,73,121,181,209]) (B 79 (L [1,11,19,79,121,181,209]) (B 83 (L [1,11,19,83,121,181,209]) (L [1,11,19,121,181,209,361])))))))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_181b : checkTree true false [] true false w_b_61 [241,967] [13] false false [11, 19, 181] 17 tree_tb_181b = true := by decide +kernel

open CaseTree in
private def tree_tb_181a : CaseTree :=
  (B 11 (B 17 S111719 (B 23 (B 29 (L [1,11,19,23,29,121,181,209]) (B 31 (L [1,11,19,23,31]) (B 37 (L [1,11,19,23,37]) (B 41 (L [1,11,19,23,41,121,181,209]) (B 43 (L [1,11,19,23,43]) (B 47 (L [1,11,19,23,47,121,181,209]) (B 53 (L [1,11,19,23,53,121,181,209]) (L [1,11,19,23,121,181,209,253,361,437,529,1331,1991,2299,2783,3439,3971,4163,4807,5819,6859,8303,10051,12167,14641])))))))) (B 29 (B 31 (L [1,11,19,29,31]) (B 37 (L [1,11,19,29,37]) (B 41 (L [1,11,19,29,41,121,181,209]) (B 43 (L [1,11,19,29,43]) (B 47 (L [1,11,19,29,47,121,181,209]) (B 53 (L [1,11,19,29,53,121,181,209]) (L [1,11,19,29,121,181,209,319,361,551,841,1331,1991,2299,3439,3509,3971]))))))) (B 31 (L [1,11,19,31,121,181,209]) (B 37 (L [1,11,19,37,121,181,209]) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (L [1,11,19,41,47,121,181,209]) (B 53 (L [1,11,19,41,53,121,181,209]) (B 59 (L [1,11,19,41,59]) (L [1,11,19,41,121,181,209,361,451,779]))))) (B 43 (L [1,11,19,43]) (B 47 (B 53 (L [1,11,19,47,53]) (L [1,11,19,47,121,181,209,361,517,893])) (B 53 (B 59 (L [1,11,19,53,59]) (L [1,11,19,53,121,181,209,361,583])) (B 59 (L [1,11,19,59,121,181,209]) (B 61 (L [1,11,19,61,121,181,209]) (B 67 (L [1,11,19,67,121,181,209]) (B 71 (L [1,11,19,71,121,181,209]) (B 73 (L [1,11,19,73,121,181,209]) (B 79 (L [1,11,19,79,121,181,209]) (B 83 (L [1,11,19,83,121,181,209]) (L [1,11,19,121,181,209,361,1331,1991,2299,3439,3971]))))))))))))))))) (B 17 (B 23 (B 29 (L [1,17,19,23,29]) (B 31 (L [1,17,19,23,31]) (B 37 (L [1,17,19,23,37]) (B 41 (L [1,17,19,23,41]) (B 43 (L [1,17,19,23,43]) (B 47 (L [1,17,19,23,47]) (L [1,17,19,23,181,289,323,361,391,437,529]))))))) (B 29 (B 31 (L [1,17,19,29,31]) (B 37 (L [1,17,19,29,37]) (B 41 (L [1,17,19,29,41]) (B 43 (L [1,17,19,29,43]) (B 47 (L [1,17,19,29,47]) (L [1,17,19,29,181,289,323,361,493,551,841])))))) (B 31 (L [1,17,19,31]) (B 37 (L [1,17,19,37]) (B 41 (B 43 (L [1,17,19,41,43]) (B 47 (L [1,17,19,41,47]) (L [1,17,19,41,181,289,323,361,697,779,1681,3077,3439,4913,5491,6137,6859,7421,11849,13243,14801]))) (B 43 (L [1,17,19,43,181,289,323,361,731,817]) (B 47 (L [1,17,19,47,181,289,323,361,799,893]) (B 53 (L [1,17,19,53,181,289,323,361,901]) (B 59 (L [1,17,19,59]) (B 61 (L [1,17,19,61,181]) (B 67 (L [1,17,19]) (B 71 (L [1,17,19,71,181]) (B 73 (L [1,17,19,73,181]) (L [1,17,19,181,289,323,361,3077,3439])))))))))))))) (B 23 (B 29 (L [1,19,23,29,181,361,437,529,551,667,841]) (B 31 (L [1,19,23,31]) (B 37 (L [1,19,23,37]) (B 41 (L [1,19,23,41]) (B 43 (L [1,19,23,43]) (B 47 (L [1,19,23,47]) (B 53 (L [1,19,23,53]) (L [1,19,23,181])))))))) (B 29 (B 31 (L [1,19,29,31]) (B 37 (L [1,19,29,37]) (B 41 (L [1,19,29,41]) (B 43 (L [1,19,29,43]) (B 47 (L [1,19,29,47]) (B 53 (L [1,19,29,53]) (L [1,19,29,181]))))))) (B 31 (B 37 (L [1,19,31,37]) (L [1,19,31,181])) (B 37 (L [1,19,37,181]) (B 41 (B 43 (L [1,19,41,43]) (B 47 (L [1,19,41,47]) (B 53 (L [1,19,41,53]) (L [1,19,41,181])))) (B 43 (B 47 (L [1,19,43,47]) (L [1,19,43,181,361,817])) (B 47 (L [1,19,47,181,361,893]) (B 53 (L [1,19,53,181]) (B 59 (L [1,19,59]) (B 61 (L [1,19,61,181]) (B 67 (L [1,19,67,181]) (L [1,19,181]))))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_tb_181a : checkTree true false [] true false w_b [] [13] true false [19, 181] 11 tree_tb_181a = true := by decide +kernel

open CaseTree in
private def tree_t3b : CaseTree :=
  (B 17 (B 19 S111719 (B 23 (B 29 (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841,1331,2057,2783,3179,3509]) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851]) (B 41 (L [1,11,17,23,41,121,187,253,289,391,451,529,697,943]) (B 43 (L [1,11,17,23,43]) (B 47 (L [1,11,17,23,47,121,187]) (B 53 (L [1,11,17,23,53,121,187]) (L [1,11,17,23,121,187,253,289,391,529])))))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187,289,319,407,493,629,841]) (B 41 (L [1,11,17,29,41,121,187]) (B 43 (L [1,11,17,29,43]) (B 47 (L [1,11,17,29,47,121,187]) (B 53 (L [1,11,17,29,53,121,187]) (L [1,11,17,29,121,187,289,319,493,841]))))))) (B 31 (B 37 (L [1,11,17,31,37]) (L [1,11,17,31,121,187])) (B 37 (B 41 (L [1,11,17,37,41,121,187,289,407,451,629,697]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47,121,187]) (B 53 (L [1,11,17,37,53,121,187]) (B 59 (L [1,11,17,37,59]) (L [1,11,17,37,121,187,289,407,629])))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47,121,187]) (B 53 (L [1,11,17,41,53,121,187]) (L [1,11,17,41,121,187,289,451,697])))) (B 43 (L [1,11,17,43]) (B 47 (L [1,11,17,47,121,187,289,517,799,1331,2057,2209,3179,4913,5687,8789,13583,14641]) (B 53 (L [1,11,17,53,121,187]) (B 59 (L [1,11,17,59,121,187]) (B 61 (L [1,11,17,61,121,187]) (B 67 (L [1,11,17]) (L [1,11,17,121,187]))))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209,253,319,361,437,451,529,551,667,779,841,943]) (B 43 (L [1,11,19,23,29,43]) (B 47 (L [1,11,19,23,29,47,121,209]) (B 53 (L [1,11,19,23,29,53,121,209]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841]))))))) (B 31 (L [1,11,19,23,31,121,209,253,341,361,437,529,589,713,961]) (B 37 (L [1,11,19,23,37,121,209]) (B 41 (B 43 (L [1,11,19,23,41,43]) (B 47 (L [1,11,19,23,41,47,121,209]) (B 53 (L [1,11,19,23,41,53,121,209]) (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971])))) (B 43 (L [1,11,19,23,43,121,209]) (B 47 (L [1,11,19,23,47,121,209,253,361,437,517,529,893,1081,1331,2209,2299,2783,3971,4807,5687,5819,6859,8303,9823,10051,11891,12167,14641]) (B 53 (L [1,11,19,23,53,121,209,253,361,437,529,583,1007,1219,1331,2299,2783,2809,3971]) (B 59 (L [1,11,19,23,59,121,209,253,361,437,529,649]) (B 61 (L [1,11,19,23,61,121,209,253,361,437,529,671]) (B 67 (L [1,11,19,23,67,121,209]) (B 71 (L [1,11,19,23,71,121,209,253,361,437,529,781]) (B 73 (L [1,11,19,23,73,121,209]) (B 79 (L [1,11,19,23,79,121,209,253,361,437,529,869]) (L [1,11,19,23,121,209,253,361,437,529])))))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209]) (B 37 (L [1,11,19,29,37,121,209]) (B 41 (B 43 (L [1,11,19,29,41,43]) (B 47 (L [1,11,19,29,41,47,121,209]) (B 53 (L [1,11,19,29,41,53,121,209]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841])))) (B 43 (L [1,11,19,29,43]) (B 47 (L [1,11,19,29,47,121,209,319,361,517,551,841,893]) (B 53 (L [1,11,19,29,53,121,209,319,361,551,583,841]) (B 59 (L [1,11,19,29,59,121,209]) (B 61 (L [1,11,19,29,61,121,209]) (B 67 (L [1,11,19,29,67,121,209]) (B 71 (L [1,11,19,29,71,121,209]) (B 73 (L [1,11,19,29,73,121,209]) (L [1,11,19,29,121,209,319,361,551,841,1331,2299,3509,3971,6061,6859,9251,10469,14641])))))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41]) (B 43 (L [1,11,19,31,43]) (L [1,11,19,31,121,209,341,361,589,961])))) (B 37 (B 41 (L [1,11,19,37,41]) (B 43 (L [1,11,19,37,43]) (L [1,11,19,37,121,209,361,407,703,1331,1369,2299,3971,4477,6859,7733,13357,14641]))) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (L [1,11,19,41,47,121,209,361,451,517,779,893,1331,1681,1927,2209,2299,3971]) (B 53 (L [1,11,19,41,53,121,209,361,451,583,779,1007,1331,1681,2173,2299,2809,3971]) (B 59 (L [1,11,19,41,59,121,209]) (B 61 (L [1,11,19,41,61,121,209]) (B 67 (L [1,11,19,41,67,121,209]) (B 71 (L [1,11,19,41,71,121,209]) (B 73 (L [1,11,19,41,73,121,209]) (B 79 (L [1,11,19,41,79,121,209,361,451,779,869]) (L [1,11,19,41,121,209,361,451,779])))))))))) (B 43 (B 47 (L [1,11,19,43,47]) (L [1,11,19,43,121,209,361,473,817])) (B 47 (B 53 (L [1,11,19,47,53,121,209,361,517,583,893]) (B 59 (L [1,11,19,47,59,121,209]) (B 61 (L [1,11,19,47,61,121,209]) (B 67 (L [1,11,19,47,67,121,209]) (B 71 (L [1,11,19,47,71,121,209]) (L [1,11,19,47,121,209,361,517,893])))))) (B 53 (B 59 (L [1,11,19,53,59,121,209]) (B 61 (L [1,11,19,53,61,121,209]) (B 67 (L [1,11,19,53,67,121,209]) (B 71 (L [1,11,19,53,71,121,209]) (B 73 (L [1,11,19,53,73,121,209]) (B 79 (L [1,11,19,53,79,121,209]) (L [1,11,19,53,121,209,361,583]))))))) (B 59 (B 61 (L [1,11,19,59,61,121,209]) (B 67 (L [1,11,19,59,67,121,209]) (L [1,11,19,59,121,209,361,649]))) (B 61 (B 67 (L [1,11,19,61,67,121,209]) (B 71 (L [1,11,19,61,71,121,209]) (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971]))) (B 67 (L [1,11,19,67,121,209,361,737]) (B 71 (B 73 (L [1,11,19,71,73,121,209]) (L [1,11,19,71,121,209,361,781,1331,1349,2299,3971])) (B 73 (L [1,11,19,73,121,209]) (B 79 (B 83 (L [1,11,19,79,83,121,209]) (L [1,11,19,79,121,209,361,869,1331,1501,2299,3971,6241,6859,9559,14641])) (B 83 (L [1,11,19,83,121,209]) (B 89 (L [1,11,19,89,121,209]) (B 97 (L [1,11,19,97,121,209]) (L [1,11,19,121,209,361])))))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37]) (L [1,11,23,29,121,253,319,529,667,841]))) (B 31 (L [1,11,23,31,121]) (B 37 (B 41 (L [1,11,23,37,41]) (L [1,11,23,37,121,253,407,529,851])) (B 41 (L [1,11,23,41,121,253,451,529,943]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47]) (B 53 (L [1,11,23,53]) (L [1,11,23,121])))))))) (B 29 (B 31 (L [1,11,29,31,121]) (B 37 (B 41 (L [1,11,29,37,41]) (L [1,11,29,37,121,319,407,841])) (B 41 (L [1,11,29,41,121]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (B 53 (L [1,11,29,53]) (L [1,11,29,121]))))))) (B 31 (B 37 (L [1,11,31,37]) (L [1,11,31,121,341,961])) (B 37 (B 41 (L [1,11,37,41,121,407,451]) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47]) (B 53 (L [1,11,37,53]) (L [1,11,37,121,407,1331,1369]))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (B 53 (L [1,11,41,53]) (L [1,11,41,121])))) (B 43 (L [1,11,43]) (B 47 (L [1,11,47,121,517,1331,2209]) (B 53 (L [1,11,53,121]) (B 59 (L [1,11,59]) (L [1,11,121,1331]))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t3b : checkTree true false [103] true false w_3_61 [241,967] [13] false true [11] 17 tree_t3b = true := by decide +kernel

open CaseTree in
private def tree_t3a : CaseTree :=
  (B 11 (B 17 (B 19 S111719 (B 23 (B 29 (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841,1331,2057,2783,3179,3509]) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851]) (B 41 (L [1,11,17,23,41,121,187,253,289,391,451,529,697,943]) (B 43 (L [1,11,17,23,43]) (B 47 (L [1,11,17,23,47,121,187]) (B 53 (L [1,11,17,23,53,121,187]) (L [1,11,17,23,121,187,253,289,391,529])))))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187,289,319,407,493,629,841]) (B 41 (L [1,11,17,29,41,121,187]) (B 43 (L [1,11,17,29,43]) (B 47 (L [1,11,17,29,47]) (B 53 (L [1,11,17,29,53]) (L [1,11,17,29,121,187,289,319,493,841]))))))) (B 31 (B 37 (L [1,11,17,31,37]) (L [1,11,17,31,121,187])) (B 37 (B 41 (L [1,11,17,37,41,121,187,289,407,451,629,697]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47]) (B 53 (L [1,11,17,37,53]) (B 59 (L [1,11,17,37,59]) (L [1,11,17,37,121,187,289,407,629])))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47]) (B 53 (L [1,11,17,41,53]) (L [1,11,17,41,121,187,289,451,697])))) (B 43 (L [1,11,17,43]) (B 47 (B 53 (L [1,11,17,47,53]) (L [1,11,17,47,121,187])) (B 53 (L [1,11,17,53,121,187,289,583,901]) (B 59 (L [1,11,17,59]) (B 61 (L [1,11,17,61,121,187]) (B 67 (L [1,11,17]) (L [1,11,17,121,187]))))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209,253,319,361,437,451,529,551,667,779,841,943]) (B 43 (L [1,11,19,23,29,43]) (B 47 (L [1,11,19,23,29,47,121,209]) (B 53 (L [1,11,19,23,29,53,121,209,253,319,361,437,529,551,583,667,841]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841]))))))) (B 31 (L [1,11,19,23,31,121,209,253,341,361,437,529,589,713,961]) (B 37 (L [1,11,19,23,37,121,209]) (B 41 (B 43 (L [1,11,19,23,41,43]) (B 47 (L [1,11,19,23,41,47,121,209]) (B 53 (L [1,11,19,23,41,53,121,209]) (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971])))) (B 43 (L [1,11,19,23,43]) (B 47 (L [1,11,19,23,47,121,209,253,361,437,517,529,893,1081,1331,2209,2299,2783,3971,4807,5687,5819,6859,8303,9823,10051,11891,12167,14641]) (B 53 (L [1,11,19,23,53,121,209,253,361,437,529,583,1007,1219,1331,2299,2783,2809,3971]) (B 59 (L [1,11,19,23,59,121,209,253,361,437,529,649]) (B 61 (L [1,11,19,23,61,121,209,253,361,437,529,671]) (B 67 (L [1,11,19,23,67,121,209]) (B 71 (L [1,11,19,23,71,121,209,253,361,437,529,781]) (B 73 (L [1,11,19,23,73,121,209]) (B 79 (L [1,11,19,23,79,121,209,253,361,437,529,869]) (L [1,11,19,23,121,209,253,361,437,529,1331,2299,2783,3971])))))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209]) (B 37 (L [1,11,19,29,37]) (B 41 (B 43 (L [1,11,19,29,41,43]) (B 47 (L [1,11,19,29,41,47]) (B 53 (L [1,11,19,29,41,53,121,209]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841])))) (B 43 (L [1,11,19,29,43]) (B 47 (L [1,11,19,29,47,121,209,319,361,517,551,841,893]) (B 53 (L [1,11,19,29,53,121,209,319,361,551,583,841]) (B 59 (L [1,11,19,29,59,121,209]) (B 61 (L [1,11,19,29,61,121,209]) (B 67 (L [1,11,19,29,67,121,209]) (B 71 (L [1,11,19,29,71,121,209]) (B 73 (L [1,11,19,29,73,121,209]) (L [1,11,19,29,121,209,319,361,551,841,1331,2299,3509,3971,6061,6859,9251,10469,14641,15979,24389,25289,38599,43681])))))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41]) (B 43 (L [1,11,19,31,43]) (L [1,11,19,31,121,209,341,361,589,961])))) (B 37 (B 41 (L [1,11,19,37,41]) (B 43 (L [1,11,19,37,43]) (B 47 (L [1,11,19,37,47]) (L [1,11,19,37,121,209,361,407,703])))) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (L [1,11,19,41,47,121,209,361,451,517,779,893,1331,1681,1927,2209,2299,3971]) (B 53 (L [1,11,19,41,53,121,209,361,451,583,779,1007,1331,1681,2173,2299,2809,3971]) (B 59 (L [1,11,19,41,59,121,209]) (B 61 (L [1,11,19,41,61,121,209]) (B 67 (L [1,11,19,41,67,121,209]) (B 71 (L [1,11,19,41,71,121,209]) (B 73 (L [1,11,19,41,73,121,209]) (B 79 (L [1,11,19,41,79,121,209,361,451,779,869]) (L [1,11,19,41,121,209,361,451,779])))))))))) (B 43 (B 47 (L [1,11,19,43,47]) (L [1,11,19,43,121,209,361,473,817])) (B 47 (B 53 (L [1,11,19,47,53,121,209,361,517,583,893]) (B 59 (L [1,11,19,47,59]) (B 61 (L [1,11,19,47,61,121,209]) (B 67 (L [1,11,19,47,67,121,209]) (B 71 (L [1,11,19,47,71,121,209]) (L [1,11,19,47,121,209,361,517,893,1331,2209,2299,3971])))))) (B 53 (B 59 (L [1,11,19,53,59,121,209]) (B 61 (L [1,11,19,53,61,121,209]) (B 67 (L [1,11,19,53,67,121,209]) (B 71 (L [1,11,19,53,71,121,209]) (B 73 (L [1,11,19,53,73,121,209]) (B 79 (L [1,11,19,53,79,121,209]) (L [1,11,19,53,121,209,361,583]))))))) (B 59 (B 61 (L [1,11,19,59,61,121,209]) (B 67 (L [1,11,19,59,67,121,209]) (L [1,11,19,59,121,209,361,649]))) (B 61 (B 67 (L [1,11,19,61,67,121,209]) (B 71 (L [1,11,19,61,71,121,209]) (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971]))) (B 67 (L [1,11,19,67,121,209,361,737]) (B 71 (B 73 (L [1,11,19,71,73,121,209]) (L [1,11,19,71,121,209,361,781,1331,1349,2299,3971,5041,6859,8591,14641,14839])) (B 73 (L [1,11,19,73,121,209]) (B 79 (B 83 (L [1,11,19,79,83,121,209]) (B 89 (L [1,11,19,79,89,121,209]) (L [1,11,19,79,121,209,361,869]))) (B 83 (L [1,11,19,83,121,209,361,913]) (B 89 (L [1,11,19,89,121,209]) (B 97 (L [1,11,19,97,121,209]) (L [1,11,19,121,209,361])))))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37]) (L [1,11,23,29,121,253,319,529,667,841]))) (B 31 (L [1,11,23,31,121]) (B 37 (B 41 (L [1,11,23,37,41]) (L [1,11,23,37,121,253,407,529,851])) (B 41 (L [1,11,23,41,121,253,451,529,943]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47]) (B 53 (L [1,11,23,53]) (L [1,11,23,121,253,529])))))))) (B 29 (B 31 (L [1,11,29,31]) (B 37 (B 41 (L [1,11,29,37,41]) (L [1,11,29,37,121,319,407,841])) (B 41 (L [1,11,29,41,121]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (B 53 (L [1,11,29,53]) (L [1,11,29,121]))))))) (B 31 (B 37 (L [1,11,31,37]) (L [1,11,31,121,341,961,1331,3751])) (B 37 (B 41 (L [1,11,37,41,121,407,451,1331,1369,1517,1681]) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47]) (B 53 (L [1,11,37,53]) (L [1,11,37,121,407,1331,1369,4477,14641]))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (B 53 (L [1,11]) (L [1,11,41,121])))) (B 43 (L [1,11,43]) (B 47 (L [1,11,47,121,517,1331,2209]) (B 53 (L [1,11,53]) (B 59 (L [1,11]) (B 61 (L [1,11,61,121]) (L [1,11,121]))))))))))))) (B 17 (B 19 (B 23 (B 29 (B 31 (L [1,17,19,23,29,31]) (B 37 (L [1,17,19,23,29,37]) (B 41 (L [1,17,19,23,29,41]) (B 43 (L [1,17,19,23,29,43]) (B 47 (L [1,17,19,23,29,47]) (L [1,17,19,23,29,289,323,361,391,437,493,529,551,667,841])))))) (B 31 (L [1,17,19,23,31]) (B 37 (L [1,17,19,23,37]) (B 41 (B 43 (L [1,17,19,23,41,43]) (B 47 (L [1,17,19,23,41,47]) (L [1,17,19,23,41,289,323,361,391,437,529,697,779,943,1681]))) (B 43 (L [1,17,19,23,43,289,323,361,391,437,529,731,817,989]) (B 47 (L [1,17,19,23,47,289,323,361,391,437,529,799,893]) (B 53 (L [1,17,19,23,53,289,323,361,391,437,529,901]) (B 59 (L [1,17,19,23,59]) (B 61 (L [1,17,19,23,61]) (B 67 (L [1,17,19,23]) (B 71 (L [1,17,19,23,71]) (L [1,17,19,23,289,323,361,391,437,529,4913,5491,6137,6647,6859,7429,8303,8993,10051,12167])))))))))))) (B 29 (B 31 (L [1,17,19,29,31]) (B 37 (L [1,17,19,29,37]) (B 41 (B 43 (L [1,17,19,29,41,43]) (B 47 (L [1,17,19,29,41,47]) (L [1,17,19,29,41,289,323,361,493,551,697,779,841]))) (B 43 (L [1,17,19,29,43,289,323,361,493,551,731,817,841]) (B 47 (L [1,17,19,29,47,289,323,361,493,551,799,841,893]) (B 53 (L [1,17,19,29,53,289,323,361,493,551,841,901]) (B 59 (L [1,17,19,29,59]) (B 61 (L [1,17,19,29,61]) (B 67 (L [1,17,19,29]) (B 71 (L [1,17,19,29]) (L [1,17,19,29,289,323,361,493,551,841]))))))))))) (B 31 (B 37 (L [1,17,19,31,37]) (B 41 (L [1,17,19,31,41]) (L [1,17,19,31,289,323,361,527,589,961]))) (B 37 (B 41 (L [1,17,19,37,41]) (L [1,17,19,37,289,323,361,629,703,1369])) (B 41 (B 43 (L [1,17,19,41,43,289,323,361,697,731,779,817]) (B 47 (L [1,17,19,41,47,289,323,361,697,779,799,893]) (B 53 (L [1,17,19,41,53,289,323,361,697,779,901]) (B 59 (L [1,17,19,41,59]) (B 61 (L [1,17,19,41,61]) (B 67 (L [1,17,19,41]) (B 71 (L [1,17,19,41]) (L [1,17,19,41,289,323,361,697,779])))))))) (B 43 (B 47 (L [1,17,19,43,47]) (B 53 (L [1,17,19,43,53]) (B 59 (L [1,17,19,43,59]) (B 61 (L [1,17,19,43,61]) (L [1,17,19,43,289,323,361,731,817]))))) (B 47 (B 53 (L [1,17,19,47,53]) (B 59 (L [1,17,19,47,59]) (B 61 (L [1,17,19,47,61]) (B 67 (L [1,17,19,47]) (L [1,17,19,47,289,323,361,799,893]))))) (B 53 (B 59 (L [1,17,19,53,59]) (B 61 (L [1,17,19,53,61]) (B 67 (L [1,17,19,53]) (B 71 (L [1,17,19,53]) (L [1,17,19,53,289,323,361,901,1007,2809,4913,5491,6137,6859]))))) (B 59 (B 61 (L [1,17,19,59,61]) (L [1,17,19,59,289,323,361,1003,1121,3481])) (B 61 (B 67 (L [1,17,19,61,67]) (L [1,17,19,61,289,323,361])) (B 67 (L [1,17,19,67]) (B 71 (L [1,17,19,71,289,323,361]) (B 73 (L [1,17,19,73]) (B 79 (L [1,17,19,79,289,323,361,1343,1501]) (B 83 (L [1,17,19]) (B 89 (L [1,17,19]) (L [1,17,19,289,323,361]))))))))))))))))) (B 23 (B 29 (B 31 (L [1,17,23,29,31]) (B 37 (L [1,17,23,29,37]) (L [1,17,23,29,289,391,493,529,667,841]))) (B 31 (L [1,17,23,31]) (B 37 (L [1,17,23,37,289,391,529,629,851,1369]) (B 41 (L [1,17,23,41]) (B 43 (L [1,17,23,43]) (B 47 (L [1,17,23,47]) (L [1,17,23,289,391,529]))))))) (B 29 (B 31 (L [1,17,29,31]) (B 37 (L [1,17,29,37,289,493,629,841]) (B 41 (L [1,17,29,41]) (B 43 (L [1,17,29,43]) (B 47 (L [1,17,29,47]) (L [1,17,29,289,493,841])))))) (B 31 (B 37 (L [1,17,31,37]) (L [1,17,31])) (B 37 (B 41 (L [1,17,37,41]) (B 43 (L [1,17,37,43]) (B 47 (L [1,17,37,47]) (B 53 (L [1,17,37,53]) (L [1,17,37]))))) (B 41 (B 43 (L [1,17,41,43]) (B 47 (L [1,17,41,47]) (L [1,17,41,289,697]))) (B 43 (B 47 (L [1,17,43,47]) (L [1,17,43])) (B 47 (L [1,17,47]) (B 53 (L [1,17,53]) (B 59 (L [1,17,59]) (L [1,17]))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,19,23,29,31]) (B 37 (L [1,19,23,29,37]) (B 41 (L [1,19,23,29,41]) (B 43 (L [1,19,23,29,43]) (B 47 (L [1,19,23,29,47]) (L [1,19,23,29,361,437,529,551,667,841])))))) (B 31 (B 37 (L [1,19,23,31,37]) (L [1,19,23,31])) (B 37 (L [1,19,23,37]) (B 41 (B 43 (L [1,19,23,41,43]) (B 47 (L [1,19,23,41,47]) (B 53 (L [1,19,23,41,53]) (L [1,19,23,41,361,437,529,779,943])))) (B 43 (L [1,19,23,43,361,437,529,817,989,1849,6859,8303,10051,12167,15523,18791,22747,35131,42527]) (B 47 (L [1,19,23,47,361,437,529,893]) (B 53 (L [1,19,23,53]) (B 59 (L [1,19,23,59]) (B 61 (L [1,19,23,61]) (B 67 (L [1,19,23]) (L [1,19,23]))))))))))) (B 29 (B 31 (L [1,19,29,31,361,551,589,841,899,961,6859,10469,11191]) (B 37 (L [1,19,29,37]) (B 41 (B 43 (L [1,19,29,41,43]) (B 47 (L [1,19,29,41,47]) (L [1,19,29,41,361,551,779,841]))) (B 43 (L [1,19,29,43,361,551,817,841]) (B 47 (L [1,19,29,47]) (B 53 (L [1,19,29,53]) (B 59 (L [1,19,29,59]) (B 61 (L [1,19,29,61]) (L [1,19,29,361,551,841]))))))))) (B 31 (B 37 (L [1,19,31,37]) (B 41 (L [1,19,31,41]) (B 43 (L [1,19,31,43]) (L [1,19,31,361,589,961,6859,11191,18259,29791])))) (B 37 (B 41 (L [1,19,37,41]) (B 43 (L [1,19,37,43]) (B 47 (L [1,19,37,47]) (L [1,19,37])))) (B 41 (B 43 (L [1,19,41,43,361,779,817]) (B 47 (L [1,19,41,47]) (B 53 (L [1,19,41,53]) (B 59 (L [1,19,41,59]) (B 61 (L [1,19,41,61]) (B 67 (L [1,19,41]) (L [1,19,41]))))))) (B 43 (B 47 (L [1,19,43,47]) (B 53 (L [1,19,43,53]) (B 59 (L [1,19,43,59]) (L [1,19,43,361,817])))) (B 47 (B 53 (L [1,19,47,53]) (B 59 (L [1,19,47,59]) (L [1,19,47,361,893]))) (B 53 (B 59 (L [1,19,53,59]) (B 61 (L [1,19,53,61]) (L [1,19,53,361,1007,2809]))) (B 59 (L [1,19,59]) (B 61 (L [1,19,61,361]) (B 67 (L [1,19,67]) (B 71 (L [1,19]) (B 73 (L [1,19,73]) (L [1,19,361])))))))))))))) (B 23 (B 29 (B 31 (L [1,23,29,31]) (B 37 (L [1,23,29,37]) (B 41 (L [1,23,29,41]) (L [1,23,29])))) (B 31 (L [1,23,31,529,713,961,12167]) (B 37 (B 41 (L [1,23,37,41]) (L [1,23,37,529,851,1369])) (B 41 (L [1,23,41]) (B 43 (L [1,23,43]) (B 47 (L [1,23,47]) (B 53 (L [1]) (L [1,23])))))))) (B 29 (B 31 (L [1,29,31,841,899,961]) (B 37 (B 41 (L [1,29,37,41]) (L [1,29,37,841])) (B 41 (L [1,29,41]) (B 43 (L [1,29,43]) (B 47 (L [1,29,47]) (L [1,29,841])))))) (B 31 (B 37 (L [1,31,37]) (B 41 (L [1,31,41]) (L [1,31]))) (B 37 (B 41 (L [1,37,41,1369,1517,1681]) (B 43 (L [1,37,43]) (B 47 (L [1,37,47]) (B 53 (L [1,37,53]) (L [1,37]))))) (B 41 (B 43 (L [1,41,43]) (B 47 (L [1]) (B 53 (L [1]) (L [1])))) (B 43 (B 47 (L [1,43,47]) (L [1,43])) (B 47 (L [1,47]) (B 53 (L [1]) (B 59 (L [1]) (L [1])))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t3a : checkTree true false [103] true false w_3 [] [13] true true [] 11 tree_t3a = true := by decide +kernel

open CaseTree in
private def tree_t4b : CaseTree :=
  (B 17 (B 19 S111719 (B 23 (B 29 (B 31 (L [1,11,17,23,29,31]) (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841])) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851]) (B 41 (L [1,11,17,23,41,121,187,253,289,391,451,529,697,943]) (B 43 (L [1,11,17,23,43]) (B 47 (L [1,11,17,23,47,121,187]) (B 53 (L [1,11,17,23,53,121,187]) (L [1,11,17,23,121,187,253,289,391,529])))))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187,289,319,407,493,629,841,1073,1331,1369,2057,3179,3509]) (B 41 (L [1,11,17,29,41,121,187,289,319,451,493,697,841]) (B 43 (L [1,11,17,29,43]) (B 47 (L [1,11,17,29,47,121,187]) (B 53 (L [1,11,17,29,53,121,187]) (L [1,11,17,29,121,187,289,319,493,841]))))))) (B 31 (B 37 (L [1,11,17,31,37]) (L [1,11,17,31,121,187])) (B 37 (B 41 (L [1,11,17,37,41,121,187,289,407,451,629,697]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47,121,187]) (B 53 (L [1,11,17,37,53,121,187]) (B 59 (L [1,11,17,37,59]) (L [1,11,17,37,121,187,289,407,629,1331,1369,2057,3179,4477,4913,6919,10693,14641,15059,22627,23273,34969,49247,50653,54043])))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47,121,187]) (B 53 (L [1,11,17,41,53,121,187]) (B 59 (L [1,11,17,41,59]) (L [1,11,17,41,121,187,289,451,697]))))) (B 43 (L [1,11,17,43,121,187]) (B 47 (B 53 (L [1,11,17,47,53]) (L [1,11,17,47,121,187])) (B 53 (L [1,11,17,53,121,187,289,583,901,1331,2057,2809,3179,4913,6413,9911,14641,15317,22627,30899,34969,47753,54043]) (B 59 (L [1,11,17,59,121,187]) (B 61 (L [1,11,17,61,121,187]) (B 67 (L [1,11,17,67,121,187]) (B 71 (L [1,11,17,71,121,187]) (L [1,11,17,121,187])))))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209,253,319,361,437,451,529,551,667,779,841,943]) (B 43 (L [1,11,19,23,29,43]) (B 47 (L [1,11,19,23,29,47,121,209]) (B 53 (L [1,11,19,23,29,53,121,209,253,319,361,437,529,551,583,667,841]) (B 59 (L [1,11,19,23,29,59,121,209]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841])))))))) (B 31 (L [1,11,19,23,31,121,209,253,341,361,437,529,589,713,961]) (B 37 (L [1,11,19,23,37,121,209]) (B 41 (B 43 (L [1,11,19,23,41,43]) (B 47 (L [1,11,19,23,41,47,121,209]) (B 53 (L [1,11,19,23,41,53,121,209,253,361,437,451,529,583,779,943]) (B 59 (L [1,11,19,23,41,59,121,209]) (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971,4807,4961,5819,6859,8303,8569,10051,10373,12167,14641,14801]))))) (B 43 (L [1,11,19,23,43,121,209]) (B 47 (B 53 (L [1,11,19,23,47,53,121,209]) (L [1,11,19,23,47,121,209,253,361,437,517,529,893,1081,1331,2209,2299,2783,3971,4807,5687,5819,6859,8303,9823,10051,11891,12167,14641])) (B 53 (B 59 (L [1,11,19,23,53,59,121,209]) (L [1,11,19,23,53,121,209,253,361,437,529,583,1007,1219,1331,2299,2783,2809,3971,4807,5819,6413,6859,8303,10051,11077,12167,13409,14641])) (B 59 (L [1,11,19,23,59,121,209,253,361,437,529,649]) (B 61 (L [1,11,19,23,61,121,209,253,361,437,529,671]) (B 67 (L [1,11,19,23,67,121,209,253,361,437,529,737]) (B 71 (L [1,11,19,23,71,121,209,253,361,437,529,781]) (B 73 (L [1,11,19,23,73,121,209]) (B 79 (L [1,11,19,23,79,121,209,253,361,437,529,869]) (B 83 (L [1,11,19,23,83,121,209,253,361,437,529,913]) (B 89 (L [1,11,19,23,89,121,209]) (L [1,11,19,23,121,209,253,361,437,529])))))))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209,319,341,361,551,589,841,899,961]) (B 37 (L [1,11,19,29,37,121,209]) (B 41 (B 43 (L [1,11,19,29,41,43]) (B 47 (L [1,11,19,29,41,47,121,209]) (B 53 (L [1,11,19,29,41,53,121,209,319,361,451,551,583,779,841]) (B 59 (L [1,11,19,29,41,59,121,209]) (B 61 (L [1,11,19,29,41,61,121,209]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841,1189,1331,1681,2299,3509,3971,4961,6061,6859,8569,9251,10469,13079,14641,14801])))))) (B 43 (L [1,11,19,29,43,121,209]) (B 47 (B 53 (L [1,11,19,29,47,53,121,209]) (L [1,11,19,29,47,121,209,319,361,517,551,841,893,1331,1363,2209,2299,3509,3971])) (B 53 (B 59 (L [1,11,19,29,53,59,121,209]) (L [1,11,19,29,53,121,209,319,361,551,583,841,1007,1331,1537,2299,2809,3509,3971])) (B 59 (L [1,11,19,29,59,121,209,319,361,551,649,841]) (B 61 (L [1,11,19,29,61,121,209,319,361,551,671,841]) (B 67 (L [1,11,19,29,67,121,209]) (B 71 (L [1,11,19,29,71,121,209,319,361,551,781,841]) (B 73 (L [1,11,19,29,73,121,209]) (B 79 (L [1,11,19,29,79,121,209,319,361,551,841,869]) (B 83 (L [1,11,19,29,83,121,209,319,361,551,841,913]) (B 89 (L [1,11,19,29,89,121,209]) (L [1,11,19,29,121,209,319,361,551,841]))))))))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41,121,209]) (B 43 (L [1,11,19,31,43]) (B 47 (L [1,11,19,31,47]) (L [1,11,19,31,121,209,341,361,589,961]))))) (B 37 (B 41 (L [1,11,19,37,41,121,209]) (B 43 (L [1,11,19,37,43]) (B 47 (L [1,11,19,37,47]) (L [1,11,19,37,121,209,361,407,703,1331,1369,2299,3971])))) (B 41 (B 43 (L [1,11,19,41,43,121,209]) (B 47 (B 53 (L [1,11,19,41,47,53,121,209]) (B 59 (L [1,11,19,41,47,59]) (L [1,11,19,41,47,121,209,361,451,517,779,893]))) (B 53 (B 59 (L [1,11,19,41,53,59,121,209]) (B 61 (L [1,11,19,41,53,61,121,209]) (L [1,11,19,41,53,121,209,361,451,583,779,1007,1331,1681,2173,2299,2809,3971,4961,6413,6859,8569,11077,14641,14801]))) (B 59 (L [1,11,19,41,59,121,209,361,451,649,779]) (B 61 (L [1,11,19,41,61,121,209,361,451,671,779]) (B 67 (L [1,11,19,41,67,121,209]) (B 71 (L [1,11,19,41,71,121,209,361,451,779,781]) (B 73 (L [1,11,19,41,73,121,209]) (B 79 (L [1,11,19,41,79,121,209,361,451,779,869]) (B 83 (L [1,11,19,41,83,121,209,361,451,779,913]) (B 89 (L [1,11,19,41,89,121,209]) (L [1,11,19,41,121,209,361,451,779,1331,1681,2299,3971,4961,6859,8569,14641,14801])))))))))))) (B 43 (B 47 (L [1,11,19,43,47]) (B 53 (L [1,11,19,43,53]) (L [1,11,19,43,121,209,361,473,817]))) (B 47 (B 53 (L [1,11,19,47,53,121,209,361,517,583,893,1007,1331,2209,2299,2491,2809,3971]) (B 59 (L [1,11,19,47,59,121,209]) (B 61 (L [1,11,19,47,61,121,209]) (B 67 (L [1,11,19,47,67,121,209]) (B 71 (L [1,11,19,47,71,121,209]) (B 73 (L [1,11,19,47,73,121,209]) (B 79 (L [1,11,19,47,79,121,209]) (L [1,11,19,47,121,209,361,517,893,1331,2209,2299,3971,5687,6859,9823,14641])))))))) (B 53 (B 59 (L [1,11,19,53,59,121,209,361,583,649]) (B 61 (L [1,11,19,53,61,121,209,361,583,671]) (B 67 (L [1,11,19,53,67,121,209]) (B 71 (L [1,11,19,53,71,121,209]) (B 73 (L [1,11,19,53,73,121,209]) (B 79 (L [1,11,19,53,79,121,209,361,583,869]) (B 83 (L [1,11,19,53,83,121,209]) (B 89 (L [1,11,19,53,89,121,209]) (L [1,11,19,53,121,209,361,583,1007,1331,2299,2809,3971]))))))))) (B 59 (B 61 (L [1,11,19,59,61,121,209]) (B 67 (L [1,11,19,59,67,121,209]) (B 71 (L [1,11,19,59,71,121,209]) (B 73 (L [1,11,19,59,73,121,209]) (B 79 (L [1,11,19,59,79,121,209]) (L [1,11,19,59,121,209,361,649])))))) (B 61 (B 67 (L [1,11,19,61,67,121,209]) (B 71 (L [1,11,19,61,71,121,209]) (B 73 (L [1,11,19,61,73,121,209]) (B 79 (L [1,11,19,61,79,121,209]) (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971]))))) (B 67 (B 71 (L [1,11,19,67,71,121,209]) (L [1,11,19,67,121,209,361,737,1273,1331,2299,3971,4489,6859,8107,14003,14641])) (B 71 (B 73 (L [1,11,19,71,73,121,209]) (B 79 (L [1,11,19,71,79,121,209]) (L [1,11,19,71,121,209,361,781,1331,1349,2299,3971]))) (B 73 (L [1,11,19,73,121,209,361,803,1331,1387,2299,3971]) (B 79 (B 83 (L [1,11,19,79,83,121,209,361,869,913]) (B 89 (L [1,11,19,79,89,121,209]) (B 97 (L [1,11,19,79,97,121,209]) (L [1,11,19,79,121,209,361,869,1331,1501,2299,3971,6241,6859,9559,14641])))) (B 83 (L [1,11,19,83,121,209,361,913,1331,1577,2299,3971,6859,6889,10043,14641]) (B 89 (L [1,11,19,89,121,209]) (B 97 (L [1,11,19,97,121,209]) (B 101 (L [1,11,19,101,121,209]) (B 107 (L [1,11,19,107,121,209]) (L [1,11,19,121,209,361])))))))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37,121]) (L [1,11,23,29,121,253,319,529,667,841,1331,2783,3509,5819,7337,9251,12167,14641]))) (B 31 (L [1,11,23,31,121]) (B 37 (B 41 (L [1,11,23,37,41]) (B 43 (L [1,11,23,37,43]) (L [1,11,23,37,121,253,407,529,851]))) (B 41 (L [1,11,23,41,121,253,451,529,943]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47,121]) (B 53 (L [1,11,23,53]) (L [1,11,23,121,253,529])))))))) (B 29 (B 31 (L [1,11,29,31,121]) (B 37 (B 41 (L [1,11,29,37,41]) (B 43 (L [1,11,29,37,43]) (L [1,11,29,37,121,319,407,841]))) (B 41 (L [1,11,29,41,121,319,451,841]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (B 53 (L [1,11,29,53]) (L [1,11,29,121,319,841]))))))) (B 31 (B 37 (L [1,11,31,37]) (B 41 (L [1,11,31,41]) (L [1,11,31,121]))) (B 37 (B 41 (B 43 (L [1,11,37,41,43]) (L [1,11,37,41,121,407,451,1331,1369,1517,1681,4477,4961,14641])) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47,121]) (B 53 (L [1,11,37,53,121]) (B 59 (L [1,11,37,59]) (L [1,11,37,121])))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (B 53 (L [1,11,41,53]) (L [1,11,41,121,451])))) (B 43 (L [1,11,43,121]) (B 47 (B 53 (L [1,11,47,53]) (L [1,11,47,121])) (B 53 (L [1,11,53,121]) (B 59 (L [1,11,59]) (B 61 (L [1,11,61,121]) (B 67 (L [1,11,67,121]) (L [1,11,121]))))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t4b : checkTree true false [] true true w_4_61 [241,967] [13,103] false true [11] 17 tree_t4b = true := by decide +kernel

open CaseTree in
private def tree_t4a : CaseTree :=
  (B 11 (B 17 (B 19 S111719 (B 23 (B 29 (B 31 (L [1,11,17,23,29,31]) (L [1,11,17,23,29,121,187,253,289,319,391,493,529,667,841])) (B 31 (L [1,11,17,23,31]) (B 37 (L [1,11,17,23,37,121,187,253,289,391,407,529,629,851,1331,1369,2057,2783,3179]) (B 41 (L [1,11,17,23,41,121,187,253,289,391,451,529,697,943]) (B 43 (L [1,11,17,23,43]) (B 47 (L [1,11,17,23,47,121,187]) (B 53 (L [1,11,17,23,53,121,187]) (L [1,11,17,23,121,187,253,289,391,529])))))))) (B 29 (B 31 (L [1,11,17,29,31]) (B 37 (L [1,11,17,29,37,121,187,289,319,407,493,629,841,1073,1331,1369,2057,3179,3509]) (B 41 (L [1,11,17,29,41,121,187,289,319,451,493,697,841]) (B 43 (L [1,11,17,29,43]) (B 47 (L [1,11,17,29,47,121,187]) (B 53 (L [1,11,17,29,53,121,187]) (L [1,11,17,29,121,187,289,319,493,841]))))))) (B 31 (B 37 (L [1,11,17,31,37]) (L [1,11,17,31,121,187])) (B 37 (B 41 (L [1,11,17,37,41,121,187,289,407,451,629,697]) (B 43 (L [1,11,17,37,43]) (B 47 (L [1,11,17,37,47,121,187]) (B 53 (L [1,11,17,37,53,121,187]) (B 59 (L [1,11,17,37,59]) (B 61 (L [1,11,17,37,61,121,187]) (L [1,11,17,37,121,187,289,407,629,1331,1369,2057,3179]))))))) (B 41 (B 43 (L [1,11,17,41,43]) (B 47 (L [1,11,17,41,47]) (B 53 (L [1,11,17,41,53,121,187]) (B 59 (L [1,11,17,41,59]) (L [1,11,17,41,121,187,289,451,697]))))) (B 43 (L [1,11,17,43]) (B 47 (B 53 (L [1,11,17,47,53]) (L [1,11,17,47,121,187,289,517,799])) (B 53 (B 59 (L [1,11,17,53,59]) (L [1,11,17,53,121,187])) (B 59 (L [1,11,17,59,121,187]) (B 61 (L [1,11,17,61,121,187]) (B 67 (L [1,11,17]) (B 71 (L [1,11,17,71,121,187]) (L [1,11,17,121,187])))))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,11,19,23,29,31]) (B 37 (L [1,11,19,23,29,37]) (B 41 (L [1,11,19,23,29,41,121,209,253,319,361,437,451,529,551,667,779,841,943]) (B 43 (L [1,11,19,23,29,43]) (B 47 (L [1,11,19,23,29,47,121,209]) (B 53 (L [1,11,19,23,29,53,121,209,253,319,361,437,529,551,583,667,841]) (B 59 (L [1,11,19,23,29,59,121,209]) (L [1,11,19,23,29,121,209,253,319,361,437,529,551,667,841])))))))) (B 31 (L [1,11,19,23,31,121,209,253,341,361,437,529,589,713,961]) (B 37 (L [1,11,19,23,37,121,209]) (B 41 (B 43 (L [1,11,19,23,41,43]) (B 47 (L [1,11,19,23,41,47,121,209]) (B 53 (L [1,11,19,23,41,53,121,209,253,361,437,451,529,583,779,943]) (B 59 (L [1,11,19,23,41,59,121,209]) (L [1,11,19,23,41,121,209,253,361,437,451,529,779,943,1331,1681,2299,2783,3971,4807,4961,5819,6859,8303,8569,10051,10373,12167,14641,14801,17917,18491,21689,25289,30613,31939,38663,43681,52877,54571]))))) (B 43 (L [1,11,19,23,43,121,209]) (B 47 (B 53 (L [1,11,19,23,47,53,121,209]) (L [1,11,19,23,47,121,209,253,361,437,517,529,893,1081,1331,2209,2299,2783,3971,4807,5687,5819,6859,8303,9823,10051,11891,12167,14641])) (B 53 (B 59 (L [1,11,19,23,53,59,121,209]) (L [1,11,19,23,53,121,209,253,361,437,529,583,1007,1219,1331,2299,2783,2809,3971,4807,5819,6413,6859,8303,10051,11077,12167,13409,14641,19133,23161,25289,28037,30613,30899,43681,52877,53371])) (B 59 (L [1,11,19,23,59,121,209,253,361,437,529,649]) (B 61 (L [1,11,19,23,61,121,209,253,361,437,529,671]) (B 67 (L [1,11,19,23,67,121,209,253,361,437,529,737]) (B 71 (L [1,11,19,23,71,121,209,253,361,437,529,781]) (B 73 (L [1,11,19,23,73,121,209]) (B 79 (L [1,11,19,23,79,121,209,253,361,437,529,869]) (B 83 (L [1,11,19,23,83,121,209,253,361,437,529,913]) (B 89 (L [1,11,19,23,89,121,209]) (L [1,11,19,23,121,209,253,361,437,529])))))))))))))))) (B 29 (B 31 (L [1,11,19,29,31,121,209,319,341,361,551,589,841,899,961]) (B 37 (L [1,11,19,29,37,121,209]) (B 41 (B 43 (L [1,11,19,29,41,43]) (B 47 (L [1,11,19,29,41,47,121,209]) (B 53 (L [1,11,19,29,41,53,121,209,319,361,451,551,583,779,841]) (B 59 (L [1,11,19,29,41,59]) (B 61 (L [1,11,19,29,41,61,121,209]) (L [1,11,19,29,41,121,209,319,361,451,551,779,841,1189,1331,1681,2299,3509,3971,4961,6061,6859,8569,9251,10469,13079,14641,14801])))))) (B 43 (L [1,11,19,29,43,121,209]) (B 47 (B 53 (L [1,11,19,29,47,53,121,209]) (L [1,11,19,29,47,121,209,319,361,517,551,841,893,1331,1363,2209,2299,3509,3971])) (B 53 (B 59 (L [1,11,19,29,53,59]) (L [1,11,19,29,53,121,209,319,361,551,583,841,1007,1331,1537,2299,2809,3509,3971])) (B 59 (L [1,11,19,29,59,121,209,319,361,551,649,841]) (B 61 (L [1,11,19,29,61,121,209,319,361,551,671,841]) (B 67 (L [1,11,19,29,67,121,209]) (B 71 (L [1,11,19,29,71,121,209,319,361,551,781,841]) (B 73 (L [1,11,19,29,73,121,209]) (B 79 (L [1,11,19,29,79,121,209,319,361,551,841,869]) (B 83 (L [1,11,19,29,83,121,209,319,361,551,841,913]) (B 89 (L [1,11,19,29,89,121,209]) (L [1,11,19,29,121,209,319,361,551,841]))))))))))))))) (B 31 (B 37 (L [1,11,19,31,37]) (B 41 (L [1,11,19,31,41]) (B 43 (L [1,11,19,31,43]) (B 47 (L [1,11,19,31,47]) (L [1,11,19,31,121,209,341,361,589,961]))))) (B 37 (B 41 (L [1,11,19,37,41]) (B 43 (L [1,11,19,37,43]) (B 47 (L [1,11,19,37,47]) (L [1,11,19,37,121,209,361,407,703,1331,1369,2299,3971])))) (B 41 (B 43 (L [1,11,19,41,43]) (B 47 (B 53 (L [1,11,19,41,47,53,121,209]) (B 59 (L [1,11,19,41,47,59]) (L [1,11,19,41,47,121,209,361,451,517,779,893]))) (B 53 (B 59 (L [1,11,19,41,53,59]) (B 61 (L [1,11,19,41,53,61,121,209]) (B 67 (L [1,11,19,41,53,67,121,209]) (L [1,11,19,41,53,121,209,361,451,583,779,1007,1331,1681,2173,2299,2809,3971])))) (B 59 (L [1,11,19,41,59,121,209,361,451,649,779]) (B 61 (L [1,11,19,41,61,121,209,361,451,671,779]) (B 67 (L [1,11,19,41,67,121,209]) (B 71 (L [1,11,19,41,71,121,209,361,451,779,781]) (B 73 (L [1,11,19,41,73,121,209]) (B 79 (L [1,11,19,41,79,121,209,361,451,779,869]) (B 83 (L [1,11,19,41,83,121,209,361,451,779,913]) (B 89 (L [1,11,19,41,89,121,209]) (B 97 (L [1,11,19,41,97,121,209]) (L [1,11,19,41,121,209,361,451,779]))))))))))))) (B 43 (B 47 (L [1,11,19,43,47]) (B 53 (L [1,11,19,43,53]) (L [1,11,19,43,121,209,361,473,817]))) (B 47 (B 53 (L [1,11,19,47,53,121,209,361,517,583,893,1007,1331,2209,2299,2491,2809,3971,5687,6413,6859,9823,11077,14641]) (B 59 (L [1,11,19,47,59,121,209]) (B 61 (L [1,11,19,47,61,121,209]) (B 67 (L [1,11,19,47,67,121,209]) (B 71 (L [1,11,19,47,71,121,209]) (B 73 (L [1,11,19,47,73,121,209]) (B 79 (L [1,11,19,47,79,121,209,361,517,869,893]) (L [1,11,19,47,121,209,361,517,893,1331,2209,2299,3971,5687,6859,9823,14641,16967,24299,25289,41971,43681])))))))) (B 53 (B 59 (L [1,11,19,53,59,121,209,361,583,649]) (B 61 (L [1,11,19,53,61,121,209,361,583,671]) (B 67 (L [1,11,19,53,67,121,209]) (B 71 (L [1,11,19,53,71,121,209]) (B 73 (L [1,11,19,53,73,121,209]) (B 79 (L [1,11,19,53,79,121,209,361,583,869]) (B 83 (L [1,11,19,53,83,121,209]) (B 89 (L [1,11,19,53,89,121,209]) (L [1,11,19,53,121,209,361,583,1007,1331,2299,2809,3971]))))))))) (B 59 (B 61 (L [1,11,19,59,61,121,209]) (B 67 (L [1,11,19,59,67,121,209]) (B 71 (L [1,11,19,59,71,121,209]) (B 73 (L [1,11,19,59,73,121,209]) (B 79 (L [1,11,19,59,79,121,209]) (L [1,11,19,59,121,209,361,649])))))) (B 61 (B 67 (L [1,11,19,61,67,121,209]) (B 71 (L [1,11,19,61,71,121,209]) (B 73 (L [1,11,19,61,73,121,209]) (B 79 (L [1,11,19,61,79,121,209]) (L [1,11,19,61,121,209,361,671,1159,1331,2299,3721,3971]))))) (B 67 (B 71 (L [1,11,19,67,71,121,209]) (B 73 (L [1,11,19,67,73,121,209]) (L [1,11,19,67,121,209,361,737,1273,1331,2299,3971]))) (B 71 (B 73 (L [1,11,19,71,73,121,209]) (B 79 (L [1,11,19,71,79,121,209]) (L [1,11,19,71,121,209,361,781,1331,1349,2299,3971]))) (B 73 (L [1,11,19,73,121,209,361,803,1331,1387,2299,3971]) (B 79 (B 83 (L [1,11,19,79,83,121,209,361,869,913]) (B 89 (L [1,11,19,79,89,121,209]) (B 97 (L [1,11,19,79,97,121,209]) (B 101 (L [1,11,19,79,101,121,209]) (L [1,11,19,79,121,209,361,869,1331,1501,2299,3971]))))) (B 83 (B 89 (L [1,11,19,83,89,121,209]) (L [1,11,19,83,121,209,361,913])) (B 89 (L [1,11,19,89,121,209]) (B 97 (L [1,11,19,97,121,209]) (B 101 (L [1,11,19,101,121,209]) (B 107 (L [1,11,19,107,121,209]) (L [1,11,19,121,209,361])))))))))))))))))))) (B 23 (B 29 (B 31 (L [1,11,23,29,31]) (B 37 (L [1,11,23,29,37]) (B 41 (L [1,11,23,29,41]) (L [1,11,23,29,121,253,319,529,667,841])))) (B 31 (L [1,11,23,31,121]) (B 37 (B 41 (L [1,11,23,37,41]) (B 43 (L [1,11,23,37,43]) (L [1,11,23,37,121,253,407,529,851]))) (B 41 (L [1,11,23,41,121,253,451,529,943]) (B 43 (L [1,11,23,43]) (B 47 (L [1,11,23,47]) (B 53 (L [1,11,23,53]) (L [1,11,23,121,253,529])))))))) (B 29 (B 31 (L [1,11,29,31,121]) (B 37 (B 41 (L [1,11,29,37,41]) (B 43 (L [1,11,29,37,43]) (L [1,11,29,37,121,319,407,841]))) (B 41 (L [1,11,29,41,121,319,451,841]) (B 43 (L [1,11,29,43]) (B 47 (L [1,11,29,47]) (B 53 (L [1,11,29,53]) (L [1,11,29,121,319,841]))))))) (B 31 (B 37 (L [1,11,31,37]) (B 41 (L [1,11,31,41]) (L [1,11,31,121]))) (B 37 (B 41 (B 43 (L [1,11,37,41,43]) (B 47 (L [1,11,37,41,47]) (L [1,11,37,41,121]))) (B 43 (L [1,11,37,43]) (B 47 (L [1,11,37,47]) (B 53 (L [1,11,37,53]) (B 59 (L [1,11,37,59]) (L [1,11,37,121])))))) (B 41 (B 43 (L [1,11,41,43]) (B 47 (L [1,11,41,47]) (B 53 (L [1,11,41,53]) (L [1,11,41,121,451])))) (B 43 (L [1,11,43]) (B 47 (B 53 (L [1,11,47,53]) (L [1,11,47,121])) (B 53 (L [1,11,53,121,583]) (B 59 (L [1,11,59]) (B 61 (L [1,11,61,121]) (B 67 (L [1,11]) (L [1,11])))))))))))))) (B 17 (B 19 (B 23 (B 29 (B 31 (L [1,17,19,23,29,31]) (B 37 (L [1,17,19,23,29,37]) (B 41 (L [1,17,19,23,29,41]) (B 43 (L [1,17,19,23,29,43]) (B 47 (L [1,17,19,23,29,47]) (L [1,17,19,23,29,289,323,361,391,437,493,529,551,667,841,4913,5491,6137,6647,6859,7429,8303,8381,8993,9367,10051,10469,11339,12167,12673,14297])))))) (B 31 (L [1,17,19,23,31,289,323,361,391,437,527,529,589,713,961]) (B 37 (L [1,17,19,23,37]) (B 41 (B 43 (L [1,17,19,23,41,43]) (B 47 (L [1,17,19,23,41,47]) (B 53 (L [1,17,19,23,41,53]) (L [1,17,19,23,41,289,323,361,391,437,529,697,779,943])))) (B 43 (L [1,17,19,23,43,289,323,361,391,437,529,731,817,989]) (B 47 (L [1,17,19,23,47,289,323,361,391,437,529,799,893,1081,2209]) (B 53 (L [1,17,19,23,53,289,323,361,391,437,529,901,1007,1219,2809,4913,5491,6137,6647,6859,7429,8303,8993,10051,12167]) (B 59 (L [1,17,19,23,59,289,323,361,391,437,529]) (B 61 (L [1,17,19,23,61,289,323,361,391,437,529]) (B 67 (L [1,17,19,23,67]) (B 71 (L [1,17,19,23,71]) (B 73 (L [1,17,19,23,73]) (B 79 (L [1,17,19,23,79,289,323,361,391,437,529]) (L [1,17,19,23,289,323,361,391,437,529])))))))))))))) (B 29 (B 31 (L [1,17,19,29,31]) (B 37 (L [1,17,19,29,37]) (B 41 (B 43 (L [1,17,19,29,41,43]) (B 47 (L [1,17,19,29,41,47]) (B 53 (L [1,17,19,29,41,53]) (L [1,17,19,29,41,289,323,361,493,551,697,779,841])))) (B 43 (L [1,17,19,29,43,289,323,361,493,551,731,817,841]) (B 47 (L [1,17,19,29,47,289,323,361,493,551,799,841,893]) (B 53 (L [1,17,19,29,53,289,323,361,493,551,841,901,1007,1537,2809]) (B 59 (L [1,17,19,29,59]) (B 61 (L [1,17,19,29,61,289,323,361,493,551,841]) (B 67 (L [1,17,19,29]) (B 71 (L [1,17,19,29,71]) (B 73 (L [1,17,19,29,73]) (B 79 (L [1,17,19,29,79,289,323,361,493,551,841]) (L [1,17,19,29,289,323,361,493,551,841]))))))))))))) (B 31 (B 37 (L [1,17,19,31,37]) (B 41 (L [1,17,19,31,41]) (B 43 (L [1,17,19,31,43]) (L [1,17,19,31,289,323,361,527,589,961])))) (B 37 (B 41 (L [1,17,19,37,41]) (B 43 (L [1,17,19,37,43]) (L [1,17,19,37,289,323,361,629,703,1369,4913,5491,6137,6859,10693,11951,13357]))) (B 41 (B 43 (L [1,17,19,41,43,289,323,361,697,731,779,817,1681,1763,1849]) (B 47 (L [1,17,19,41,47,289,323,361,697,779,799,893,1681,1927,2209]) (B 53 (L [1,17,19,41,53,289,323,361,697,779,901,1007,1681,2173,2809,4913,5491,6137,6859,11849,13243,14801,15317,17119,19133,28577,31939,36941,41287,47753,53371]) (B 59 (L [1,17,19,41,59]) (B 61 (L [1,17,19,41,61,289,323,361,697,779]) (B 67 (L [1,17,19,41]) (B 71 (L [1,17,19,41,71]) (B 73 (L [1,17,19,41,73]) (B 79 (L [1,17,19,41,79,289,323,361,697,779]) (L [1,17,19,41,289,323,361,697,779,1681,4913,5491,6137,6859,11849,13243,14801])))))))))) (B 43 (B 47 (L [1,17,19,43,47,289,323,361,731,799,817,893]) (B 53 (L [1,17,19,43,53,289,323,361,731,817,901]) (B 59 (L [1,17,19,43,59]) (B 61 (L [1,17,19,43,61]) (B 67 (L [1,17,19,43]) (L [1,17,19,43,289,323,361,731,817,1849])))))) (B 47 (B 53 (L [1,17,19,47,53,289,323,361,799,893,901]) (B 59 (L [1,17,19,47,59]) (B 61 (L [1,17,19,47,61]) (B 67 (L [1,17,19,47]) (B 71 (L [1,17,19,47]) (L [1,17,19,47,289,323,361,799,893,2209,4913,5491,6137,6859,13583])))))) (B 53 (B 59 (L [1,17,19,53,59]) (B 61 (L [1,17,19,53,61]) (B 67 (L [1,17,19,53]) (B 71 (L [1,17,19,53,71]) (B 73 (L [1,17,19,53,73]) (B 79 (L [1,17,19,53,79,289,323,361,901]) (B 83 (L [1,17,19,53]) (L [1,17,19,53,289,323,361,901])))))))) (B 59 (B 61 (L [1,17,19,59,61]) (B 67 (L [1,17,19,59]) (L [1,17,19,59,289,323,361,1003,1121,3481]))) (B 61 (B 67 (L [1,17,19,61,67]) (B 71 (L [1,17,19,61,71]) (L [1,17,19,61,289,323,361,1037,1159,3721]))) (B 67 (L [1,17,19,67]) (B 71 (L [1,17,19,71,289,323,361,1207,1349]) (B 73 (L [1,17,19,73,289,323,361]) (B 79 (B 83 (L [1,17,19,79,83]) (B 89 (L [1,17,19,79,89]) (L [1,17,19,79,289,323,361,1343,1501]))) (B 83 (L [1,17,19,83,289,323,361]) (B 89 (L [1,17,19,89]) (B 97 (L [1,17,19,97]) (L [1,17,19,289,323,361])))))))))))))))))) (B 23 (B 29 (B 31 (L [1,17,23,29,31]) (B 37 (L [1,17,23,29,37]) (L [1,17,23,29,289,391,493,529,667,841]))) (B 31 (L [1,17,23,31]) (B 37 (B 41 (L [1,17,23,37,41]) (L [1,17,23,37,289,391,529,629,851])) (B 41 (L [1,17,23,41]) (B 43 (L [1,17,23,43]) (B 47 (L [1,17,23,47]) (B 53 (L [1,17,23,53]) (L [1,17,23])))))))) (B 29 (B 31 (L [1,17,29,31]) (B 37 (B 41 (L [1,17,29,37,41]) (L [1,17,29,37,289,493,629,841])) (B 41 (L [1,17,29,41]) (B 43 (L [1,17,29,43]) (B 47 (L [1,17,29,47]) (B 53 (L [1,17,29,53]) (L [1,17,29]))))))) (B 31 (B 37 (L [1,17,31,37]) (L [1,17,31,289,527,961])) (B 37 (B 41 (L [1,17,37,41,289,629,697]) (B 43 (L [1,17,37,43]) (B 47 (L [1,17,37,47]) (B 53 (L [1,17,37,53]) (L [1,17,37,289,629,1369]))))) (B 41 (B 43 (L [1,17,41,43]) (B 47 (L [1,17,41,47]) (B 53 (L [1,17,41,53]) (L [1,17,41])))) (B 43 (B 47 (L [1,17,43,47]) (L [1,17,43])) (B 47 (L [1,17,47,289,799]) (B 53 (L [1,17,53]) (B 59 (L [1,17,59]) (B 61 (L [1,17]) (L [1,17])))))))))))) (B 19 (B 23 (B 29 (B 31 (L [1,19,23,29,31]) (B 37 (L [1,19,23,29,37]) (B 41 (L [1,19,23,29,41]) (B 43 (L [1,19,23,29,43]) (B 47 (L [1,19,23,29,47]) (B 53 (L [1,19,23,29,53]) (L [1,19,23,29,361,437,529,551,667,841]))))))) (B 31 (B 37 (L [1,19,23,31,37]) (L [1,19,23,31,361,437,529,589,713,961])) (B 37 (L [1,19,23,37,361,437,529,703,851]) (B 41 (B 43 (L [1,19,23,41,43]) (B 47 (L [1,19,23,41,47]) (B 53 (L [1,19,23,41,53]) (L [1,19,23,41,361,437,529,779,943])))) (B 43 (B 47 (L [1,19,23,43,47]) (L [1,19,23,43,361,437,529,817,989])) (B 47 (B 53 (L [1,19,23,47,53]) (L [1,19,23,47])) (B 53 (L [1,19,23,53,361,437,529]) (B 59 (L [1,19,23,59]) (B 61 (L [1,19,23,61]) (B 67 (L [1,19,23,67]) (L [1,19,23,361,437,529]))))))))))) (B 29 (B 31 (B 37 (L [1,19,29,31,37]) (L [1,19,29,31])) (B 37 (L [1,19,29,37]) (B 41 (B 43 (L [1,19,29,41,43]) (B 47 (L [1,19,29,41,47]) (B 53 (L [1,19,29,41,53]) (L [1,19,29,41,361,551,779,841])))) (B 43 (B 47 (L [1,19,29,43,47]) (L [1,19,29,43,361,551,817,841])) (B 47 (L [1,19,29,47,361,551,841,893,1363,2209]) (B 53 (L [1,19,29,53,361,551,841]) (B 59 (L [1,19,29,59]) (B 61 (L [1,19,29,61]) (B 67 (L [1,19,29,67]) (L [1,19,29,361,551,841])))))))))) (B 31 (B 37 (L [1,19,31,37]) (B 41 (L [1,19,31,41]) (B 43 (L [1,19,31,43]) (B 47 (L [1,19,31,47]) (L [1,19,31,361,589,961]))))) (B 37 (B 41 (L [1,19,37,41]) (B 43 (L [1,19,37,43]) (B 47 (L [1,19,37,47]) (L [1,19,37,361,703])))) (B 41 (B 43 (B 47 (L [1,19,41,43,47]) (L [1,19,41,43,361,779,817,1681,1763,1849])) (B 47 (B 53 (L [1,19,41,47,53]) (L [1,19,41,47])) (B 53 (L [1,19,41,53,361,779,1007,1681,2173,2809]) (B 59 (L [1,19,41,59]) (B 61 (L [1,19,41,61]) (B 67 (L [1,19,41,67]) (B 71 (L [1,19,41]) (L [1,19,41,361,779])))))))) (B 43 (B 47 (L [1,19,43,47,361,817,893]) (B 53 (L [1,19,43,53]) (B 59 (L [1,19,43,59]) (B 61 (L [1,19,43,61]) (B 67 (L [1,19,43]) (L [1,19,43])))))) (B 47 (B 53 (L [1,19,47,53]) (B 59 (L [1,19,47,59]) (B 61 (L [1,19,47,61]) (B 67 (L [1,19,47]) (L [1,19,47]))))) (B 53 (B 59 (L [1,19,53,59]) (B 61 (L [1,19,53,61]) (B 67 (L [1,19,53,67]) (L [1,19,53,361,1007,2809])))) (B 59 (B 61 (L [1,19,59,61]) (L [1,19,59,361])) (B 61 (B 67 (L [1,19,61,67]) (L [1,19,61])) (B 67 (L [1,19,67]) (B 71 (L [1,19,71]) (B 73 (L [1,19,73]) (B 79 (L [1,19,79]) (L [1,19,361]))))))))))))))) (B 23 (B 29 (B 31 (L [1,23,29,31]) (B 37 (L [1,23,29,37]) (B 41 (L [1,23,29,41]) (L [1,23,29,529,667,841])))) (B 31 (B 37 (L [1,23,31,37]) (L [1,23,31])) (B 37 (B 41 (L [1,23,37,41]) (B 43 (L [1,23,37,43]) (L [1,23,37,529,851]))) (B 41 (L [1,23,41,529,943]) (B 43 (L [1,23,43]) (B 47 (L [1,23,47]) (B 53 (L [1,23,53]) (L [1,23])))))))) (B 29 (B 31 (B 37 (L [1,29,31,37]) (L [1,29,31])) (B 37 (B 41 (L [1,29,37,41]) (B 43 (L [1,29,37,43]) (L [1,29,37,841]))) (B 41 (L [1,29,41,841]) (B 43 (L [1,29,43]) (B 47 (L [1,29,47]) (B 53 (L [1]) (L [1,29]))))))) (B 31 (B 37 (L [1,31,37]) (B 41 (L [1,31,41]) (L [1,31]))) (B 37 (B 41 (B 43 (L [1,37,41,43]) (B 47 (L [1,37,41,47]) (L [1,37,41]))) (B 43 (L [1,37,43]) (B 47 (L [1,37,47]) (B 53 (L [1,37,53]) (L [1,37,1369]))))) (B 41 (B 43 (L [1,41,43]) (B 47 (L [1,41,47]) (B 53 (L [1]) (L [1,41])))) (B 43 (B 47 (L [1,43,47]) (B 53 (L [1,43,53]) (L [1,43]))) (B 47 (B 53 (L [1]) (L [1,47])) (B 53 (L [1]) (B 59 (L [1]) (L [1])))))))))))))
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_tree_t4a : checkTree true false [] true true w_4 [] [13,103] true true [] 11 tree_t4a = true := by decide +kernel


open WTree in
private def wt_no61 : WTree :=
  (N 5503 120000 ((1000199:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) (N 241 10992 ((1004333:ℚ)/1000000) (N 103 1605 ((1010969:ℚ)/1000000) (N 37 146 ((208273:ℚ)/200000) (N 13 185 ((34023:ℚ)/31250) (N 7 7 ((136092:ℚ)/109375) E E) (N 31 1737 ((1033449:ℚ)/1000000) E E)) (N 67 4101 ((1015421:ℚ)/1000000) (N 43 3517 ((1023839:ℚ)/1000000) E E) (N 73 7785 ((25349:ℚ)/25000) E E))) (N 163 2493 ((1006943:ℚ)/1000000) (N 151 6082 ((503477:ℚ)/500000) (N 127 11302 ((1008053:ℚ)/1000000) E E) (N 157 548 ((1010057:ℚ)/1000000) E E)) (N 211 820 ((503599:ℚ)/500000) (N 193 2680 ((1005933:ℚ)/1000000) E E) E))) (N 373 22474 ((1002771:ℚ)/1000000) (N 313 4285 ((62729:ℚ)/62500) (N 277 15387 ((1003741:ℚ)/1000000) (N 271 956 ((201159:ℚ)/200000) E E) (N 283 18184 ((250911:ℚ)/250000) E E)) (N 367 1404 ((251039:ℚ)/250000) (N 331 841 ((502707:ℚ)/500000) E E) E)) (N 463 34262 ((1002219:ℚ)/1000000) (N 421 28172 ((1002447:ℚ)/1000000) (N 397 20836 ((125327:ℚ)/125000) E E) (N 457 20108 ((62643:ℚ)/62500) E E)) (N 523 23012 ((501:ℚ)/500) (N 487 24694 ((200427:ℚ)/200000) E E) E)))) (N 1033 13160 ((1001121:ℚ)/1000000) (N 733 32252 ((1001427:ℚ)/1000000) (N 631 33901 ((250411:ℚ)/250000) (N 577 2265 ((1002619:ℚ)/1000000) (N 547 2092 ((1002787:ℚ)/1000000) E E) (N 607 2307 ((1002517:ℚ)/1000000) E E)) (N 691 2280 ((1002327:ℚ)/1000000) (N 661 2301 ((200477:ℚ)/200000) E E) E)) (N 907 38464 ((200231:ℚ)/200000) (N 787 35090 ((62583:ℚ)/62500) (N 751 10872 ((250379:ℚ)/250000) E E) (N 823 60902 ((31289:ℚ)/31250) E E)) (N 991 13989 ((1001153:ℚ)/1000000) (N 967 3672 ((50079:ℚ)/50000) E E) E))) (N 1303 57333 ((1000803:ℚ)/1000000) (N 1213 46094 ((250217:ℚ)/250000) (N 1093 48093 ((1000957:ℚ)/1000000) (N 1087 93482 ((500471:ℚ)/500000) E E) (N 1153 120000 ((250221:ℚ)/250000) E E)) (N 1297 4437 ((1001223:ℚ)/1000000) (N 1291 49058 ((62551:ℚ)/62500) E E) E)) (N 1423 19050 ((125101:ℚ)/125000) (N 1327 42464 ((1000801:ℚ)/1000000) (N 1321 17860 ((100087:ℚ)/100000) E E) (N 1381 13074 ((500439:ℚ)/500000) E E)) (N 1471 55898 ((250179:ℚ)/250000) (N 1447 63668 ((1000723:ℚ)/1000000) E E) E))))) (N 3607 12823 ((500217:ℚ)/500000) (N 2551 9392 ((500303:ℚ)/500000) (N 1951 24694 ((500297:ℚ)/500000) (N 1783 120000 ((500289:ℚ)/500000) (N 1627 6156 ((50047:ℚ)/50000) (N 1597 99014 ((1000647:ℚ)/1000000) E E) (N 1747 55904 ((1000609:ℚ)/1000000) E E)) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1801 16396 ((500339:ℚ)/500000) E E) (N 1933 73454 ((200109:ℚ)/200000) E E))) (N 2311 5040 ((100083:ℚ)/100000) (N 2203 27030 ((62533:ℚ)/62500) (N 2143 94292 ((125061:ℚ)/125000) E E) (N 2221 7095 ((1000733:ℚ)/1000000) E E)) (N 2503 29853 ((1000467:ℚ)/1000000) (N 2383 104852 ((1000439:ℚ)/1000000) E E) E))) (N 3181 7877 ((1000569:ℚ)/1000000) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) (N 2593 30772 ((1000451:ℚ)/1000000) E E) (N 2683 118052 ((100039:ℚ)/100000) E E)) (N 3001 33901 ((1000393:ℚ)/1000000) (N 2887 92384 ((1000369:ℚ)/1000000) E E) E)) (N 3391 12124 ((50023:ℚ)/50000) (N 3343 120000 ((250079:ℚ)/250000) (N 3253 120000 ((40013:ℚ)/40000) E E) (N 3361 120000 ((200063:ℚ)/200000) E E)) (N 3571 120000 ((1000297:ℚ)/1000000) (N 3433 120000 ((250077:ℚ)/250000) E E) E)))) (N 4447 14187 ((500183:ℚ)/500000) (N 3943 31544 ((500159:ℚ)/500000) (N 3697 13160 ((1000423:ℚ)/1000000) (N 3637 120000 ((250073:ℚ)/250000) (N 3631 116193 ((1000293:ℚ)/1000000) E E) (N 3673 39218 ((250081:ℚ)/250000) E E)) (N 3823 120000 ((1000279:ℚ)/1000000) (N 3727 120000 ((200057:ℚ)/200000) E E) E)) (N 4231 10259 ((62527:ℚ)/62500) (N 4027 14187 ((100039:ℚ)/100000) (N 3967 12661 ((1000411:ℚ)/1000000) E E) (N 4201 120000 ((200051:ℚ)/200000) E E)) (N 4441 35528 ((500141:ℚ)/500000) (N 4327 120000 ((125031:ℚ)/125000) E E) E))) (N 4831 16531 ((1000329:ℚ)/1000000) (N 4621 11114 ((1000397:ℚ)/1000000) (N 4513 120000 ((1000239:ℚ)/1000000) (N 4483 35864 ((1000279:ℚ)/1000000) E E) (N 4597 120000 ((200047:ℚ)/200000) E E)) (N 4663 120000 ((125029:ℚ)/125000) (N 4657 120000 ((125029:ℚ)/125000) E E) E)) (N 5167 17546 ((250077:ℚ)/250000) (N 5023 120000 ((125027:ℚ)/125000) (N 4993 120000 ((1000217:ℚ)/1000000) E E) (N 5101 120000 ((1000213:ℚ)/1000000) E E)) (N 5323 120000 ((200041:ℚ)/200000) (N 5281 120000 ((1000207:ℚ)/1000000) E E) E)))))) (N 11467 120000 ((125013:ℚ)/125000) (N 8191 25644 ((1000201:ℚ)/1000000) (N 7207 120000 ((250039:ℚ)/250000) (N 6361 20836 ((500127:ℚ)/500000) (N 5881 120000 ((1000187:ℚ)/1000000) (N 5737 120000 ((1000191:ℚ)/1000000) (N 5623 44984 ((1000223:ℚ)/1000000) E E) (N 5791 46328 ((125027:ℚ)/125000) E E)) (N 6247 120000 ((1000177:ℚ)/1000000) (N 6007 120000 ((125023:ℚ)/125000) E E) (N 6277 20621 ((1000257:ℚ)/1000000) E E))) (N 6907 120000 ((500081:ℚ)/500000) (N 6763 120000 ((200033:ℚ)/200000) (N 6367 120000 ((500087:ℚ)/500000) E E) (N 6781 120000 ((200033:ℚ)/200000) E E)) (N 6991 55929 ((1000179:ℚ)/1000000) (N 6961 22474 ((1000233:ℚ)/1000000) E E) E))) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7411 14822 ((3706:ℚ)/3705) (N 7333 120000 ((500077:ℚ)/500000) (N 7213 120000 ((250039:ℚ)/250000) E E) (N 7393 120000 ((125019:ℚ)/125000) E E)) (N 7687 24393 ((1000213:ℚ)/1000000) (N 7561 15122 ((3781:ℚ)/3780) E E) E)) (N 7963 63704 ((1000157:ℚ)/1000000) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7873 62985 ((1000159:ℚ)/1000000) E E) (N 7933 63464 ((500079:ℚ)/500000) E E)) (N 8053 120000 ((1000141:ℚ)/1000000) (N 8017 25002 ((200041:ℚ)/200000) E E) E)))) (N 9811 78488 ((15627:ℚ)/15625) (N 9157 27780 ((500091:ℚ)/500000) (N 8863 120000 ((100013:ℚ)/100000) (N 8431 67448 ((1000149:ℚ)/1000000) (N 8263 66104 ((125019:ℚ)/125000) E E) (N 8461 26318 ((200039:ℚ)/200000) E E)) (N 8893 71144 ((1000141:ℚ)/1000000) (N 8887 120000 ((100013:ℚ)/100000) E E) E)) (N 9397 28574 ((1000177:ℚ)/1000000) (N 9283 120000 ((8001:ℚ)/8000) (N 9241 28172 ((50009:ℚ)/50000) E E) (N 9343 120000 ((250031:ℚ)/250000) E E)) (N 9661 120000 ((1000121:ℚ)/1000000) (N 9613 120000 ((1000121:ℚ)/1000000) E E) E))) (N 10753 120000 ((100011:ℚ)/100000) (N 10567 120000 ((62507:ℚ)/62500) (N 10267 30306 ((250041:ℚ)/250000) (N 10111 120000 ((250029:ℚ)/250000) E E) (N 10333 120000 ((500057:ℚ)/500000) E E)) (N 10687 120000 ((1000111:ℚ)/1000000) (N 10657 31252 ((500079:ℚ)/500000) E E) E)) (N 11131 120000 ((1000107:ℚ)/1000000) (N 11071 120000 ((1000107:ℚ)/1000000) (N 11047 32261 ((1000153:ℚ)/1000000) E E) (N 11083 88664 ((1000113:ℚ)/1000000) E E)) (N 11383 120000 ((200021:ℚ)/200000) (N 11287 32789 ((20003:ℚ)/20000) E E) E))))) (N 16381 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11833 120000 ((500051:ℚ)/500000) (N 11551 120000 ((125013:ℚ)/125000) (N 11527 32789 ((250037:ℚ)/250000) E E) (N 11593 120000 ((1000103:ℚ)/1000000) E E)) (N 12343 120000 ((500049:ℚ)/500000) (N 12007 120000 ((10001:ℚ)/10000) E E) E)) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15583 120000 ((1000081:ℚ)/1000000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) (N 15373 120000 ((500041:ℚ)/500000) E E)) (N 16033 120000 ((12501:ℚ)/12500) (N 15607 120000 ((1000081:ℚ)/1000000) E E) E)))) (N 22093 120000 ((500031:ℚ)/500000) (N 18523 120000 ((1000071:ℚ)/1000000) (N 17623 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) (N 16411 120000 ((500039:ℚ)/500000) E E) (N 17467 120000 ((500037:ℚ)/500000) E E)) (N 18481 120000 ((1000071:ℚ)/1000000) (N 18313 120000 ((125009:ℚ)/125000) E E) E)) (N 20533 120000 ((500033:ℚ)/500000) (N 20023 120000 ((1000067:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) E E) (N 20107 40214 ((10054:ℚ)/10053) E E)) (N 21313 120000 ((15626:ℚ)/15625) (N 20743 120000 ((200013:ℚ)/200000) E E) E))) (N 26293 120000 ((200011:ℚ)/200000) (N 23977 120000 ((1000059:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) (N 22573 120000 ((1000061:ℚ)/1000000) E E) (N 23053 120000 ((1000061:ℚ)/1000000) E E)) (N 25183 120000 ((1000057:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) (N 27763 120000 ((1000053:ℚ)/1000000) E E) (N 29023 120000 ((250013:ℚ)/250000) E E)) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_no61 : checkWTreeK [11,17,19,61] [61] 1 23 true false false false wt_no61 wt_no61 = true := by decide +kernel

open CaseTreeK in
private def tk_no61 : CaseTreeK :=
  (B 23 (L 10 [1,11,17,19,23,61,121,187,209,253,289,323,361,391,437,529,671]) (B 29 (L 10 [1,11,17,19,29,61,121,187,209,289,319,323,361,493,551,671]) (B 31 (L 10 [1,11,17,19,31,61,121]) (B 37 (L 10 [1,11,17,19,37,61,121]) (B 41 (L 10 [1,11,17,19,41,61,121,187,209,289,323,361,451,671,697,779]) (B 43 (L 10 [1,11,17,19,43,61,121]) (B 47 (L 10 [1,11,17,19,47,61,121,187,209,289,323,361,517,671,799]) (B 53 (L 10 [1,11,17,19,53,61,121,187,209,289,323,361,583,671]) (B 59 (L 10 [1,11,17,19,59,61,121,187,209,289,323,361,649,671]) (B 67 (L 10 [1,11,17,19,61,67,121]) (B 71 (L 10 [1,11,17,19,61,71,121,187,209,289,323,361,671,781]) (B 73 (L 10 [1,11,17,19,61,73,121,187,209,289,323,361,671]) (B 79 (L 10 [1,11,17,19,61,79,121,187,209,289,323,361,671]) (L 12 [1,11,17,19,61,121,187,209,289,323,361,671,1037,1159,1331,2057,2299,3179,3553,3721,3971,4913,5491,6137,6859,7381,11407,12749,14641,17629,19703,22021,22627,25289,34969,39083]))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_no61 : checkTreeK false false [11,17,19,61] [61] true false false false wt_no61.lookup [] [13] false false false false false false [11,17,19,61] 23 tk_no61 = true := by decide +kernel

open WTree in
private def wt_181a : WTree :=
  (N 5323 120000 ((200041:ℚ)/200000) (N 1471 55898 ((250179:ℚ)/250000) (N 523 23012 ((501:ℚ)/500) (N 211 820 ((503599:ℚ)/500000) (N 73 7785 ((25349:ℚ)/25000) (N 37 146 ((208273:ℚ)/200000) (N 13 185 ((34023:ℚ)/31250) (N 7 7 ((136092:ℚ)/109375) E E) (N 31 110 ((1051421:ℚ)/1000000) E E)) (N 61 939 ((254641:ℚ)/250000) (N 43 3517 ((1023839:ℚ)/1000000) E E) (N 67 4101 ((1015421:ℚ)/1000000) E E))) (N 157 548 ((1010057:ℚ)/1000000) (N 127 11302 ((1008053:ℚ)/1000000) (N 103 1605 ((1010969:ℚ)/1000000) E E) (N 151 6082 ((503477:ℚ)/500000) E E)) (N 193 2680 ((1005933:ℚ)/1000000) (N 163 2493 ((1006943:ℚ)/1000000) E E) E))) (N 367 1404 ((251039:ℚ)/250000) (N 283 18184 ((250911:ℚ)/250000) (N 271 956 ((201159:ℚ)/200000) (N 241 10992 ((1004333:ℚ)/1000000) E E) (N 277 15387 ((1003741:ℚ)/1000000) E E)) (N 331 841 ((502707:ℚ)/500000) (N 313 4285 ((62729:ℚ)/62500) E E) E)) (N 457 20108 ((62643:ℚ)/62500) (N 397 20836 ((125327:ℚ)/125000) (N 373 22474 ((1002771:ℚ)/1000000) E E) (N 421 28172 ((1002447:ℚ)/1000000) E E)) (N 487 24694 ((200427:ℚ)/200000) (N 463 34262 ((1002219:ℚ)/1000000) E E) E)))) (N 991 13989 ((1001153:ℚ)/1000000) (N 691 2280 ((1002327:ℚ)/1000000) (N 607 2307 ((1002517:ℚ)/1000000) (N 547 2092 ((1002787:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) E E) (N 577 2265 ((1002619:ℚ)/1000000) E E)) (N 661 2301 ((200477:ℚ)/200000) (N 631 33901 ((250411:ℚ)/250000) E E) E)) (N 823 60902 ((31289:ℚ)/31250) (N 751 10872 ((250379:ℚ)/250000) (N 733 32252 ((1001427:ℚ)/1000000) E E) (N 787 35090 ((62583:ℚ)/62500) E E)) (N 967 3672 ((50079:ℚ)/50000) (N 907 38464 ((200231:ℚ)/200000) E E) E))) (N 1297 4437 ((1001223:ℚ)/1000000) (N 1153 120000 ((250221:ℚ)/250000) (N 1087 93482 ((500471:ℚ)/500000) (N 1033 13160 ((1001121:ℚ)/1000000) E E) (N 1093 48093 ((1000957:ℚ)/1000000) E E)) (N 1291 49058 ((62551:ℚ)/62500) (N 1213 46094 ((250217:ℚ)/250000) E E) E)) (N 1381 13074 ((500439:ℚ)/500000) (N 1321 17860 ((100087:ℚ)/100000) (N 1303 57333 ((1000803:ℚ)/1000000) E E) (N 1327 42464 ((1000801:ℚ)/1000000) E E)) (N 1447 63668 ((1000723:ℚ)/1000000) (N 1423 19050 ((125101:ℚ)/125000) E E) E))))) (N 3433 120000 ((250077:ℚ)/250000) (N 2383 104852 ((1000439:ℚ)/1000000) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1747 55904 ((1000609:ℚ)/1000000) (N 1597 99014 ((1000647:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) E E) (N 1627 6156 ((50047:ℚ)/50000) E E)) (N 1801 16396 ((500339:ℚ)/500000) (N 1783 120000 ((500289:ℚ)/500000) E E) E)) (N 2203 27030 ((62533:ℚ)/62500) (N 1951 24694 ((500297:ℚ)/500000) (N 1933 73454 ((200109:ℚ)/200000) E E) (N 2143 94292 ((125061:ℚ)/125000) E E)) (N 2311 5040 ((100083:ℚ)/100000) (N 2221 7095 ((1000733:ℚ)/1000000) E E) E))) (N 2887 92384 ((1000369:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) (N 2551 9392 ((500303:ℚ)/500000) (N 2503 29853 ((1000467:ℚ)/1000000) E E) (N 2593 30772 ((1000451:ℚ)/1000000) E E)) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2683 118052 ((100039:ℚ)/100000) E E) E)) (N 3343 120000 ((250079:ℚ)/250000) (N 3181 7877 ((1000569:ℚ)/1000000) (N 3001 33901 ((1000393:ℚ)/1000000) E E) (N 3253 120000 ((40013:ℚ)/40000) E E)) (N 3391 12124 ((50023:ℚ)/50000) (N 3361 120000 ((200063:ℚ)/200000) E E) E)))) (N 4327 120000 ((125031:ℚ)/125000) (N 3727 120000 ((200057:ℚ)/200000) (N 3637 120000 ((250073:ℚ)/250000) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) (N 3631 116193 ((1000293:ℚ)/1000000) E E)) (N 3697 13160 ((1000423:ℚ)/1000000) (N 3673 39218 ((250081:ℚ)/250000) E E) E)) (N 4027 14187 ((100039:ℚ)/100000) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) (N 3967 12661 ((1000411:ℚ)/1000000) E E)) (N 4231 10259 ((62527:ℚ)/62500) (N 4201 120000 ((200051:ℚ)/200000) E E) E))) (N 4663 120000 ((125029:ℚ)/125000) (N 4597 120000 ((200047:ℚ)/200000) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) (N 4483 35864 ((1000279:ℚ)/1000000) E E)) (N 4657 120000 ((125029:ℚ)/125000) (N 4621 11114 ((1000397:ℚ)/1000000) E E) E)) (N 5101 120000 ((1000213:ℚ)/1000000) (N 4993 120000 ((1000217:ℚ)/1000000) (N 4831 16531 ((1000329:ℚ)/1000000) E E) (N 5023 120000 ((125027:ℚ)/125000) E E)) (N 5281 120000 ((1000207:ℚ)/1000000) (N 5167 17546 ((250077:ℚ)/250000) E E) E)))))) (N 11287 32789 ((20003:ℚ)/20000) (N 8017 25002 ((200041:ℚ)/200000) (N 6961 22474 ((1000233:ℚ)/1000000) (N 6247 120000 ((1000177:ℚ)/1000000) (N 5791 46328 ((125027:ℚ)/125000) (N 5623 44984 ((1000223:ℚ)/1000000) (N 5503 120000 ((1000199:ℚ)/1000000) E E) (N 5737 120000 ((1000191:ℚ)/1000000) E E)) (N 6007 120000 ((125023:ℚ)/125000) (N 5881 120000 ((1000187:ℚ)/1000000) E E) E)) (N 6763 120000 ((200033:ℚ)/200000) (N 6361 20836 ((500127:ℚ)/500000) (N 6277 20621 ((1000257:ℚ)/1000000) E E) (N 6367 120000 ((500087:ℚ)/500000) E E)) (N 6907 120000 ((500081:ℚ)/500000) (N 6781 120000 ((200033:ℚ)/200000) E E) E))) (N 7561 15122 ((3781:ℚ)/3780) (N 7333 120000 ((500077:ℚ)/500000) (N 7207 120000 ((250039:ℚ)/250000) (N 6991 55929 ((1000179:ℚ)/1000000) E E) (N 7213 120000 ((250039:ℚ)/250000) E E)) (N 7411 14822 ((3706:ℚ)/3705) (N 7393 120000 ((125019:ℚ)/125000) E E) E)) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7687 24393 ((1000213:ℚ)/1000000) E E) (N 7873 62985 ((1000159:ℚ)/1000000) E E)) (N 7963 63704 ((1000157:ℚ)/1000000) (N 7933 63464 ((500079:ℚ)/500000) E E) E)))) (N 9613 120000 ((1000121:ℚ)/1000000) (N 8887 120000 ((100013:ℚ)/100000) (N 8431 67448 ((1000149:ℚ)/1000000) (N 8191 25644 ((1000201:ℚ)/1000000) (N 8053 120000 ((1000141:ℚ)/1000000) E E) (N 8263 66104 ((125019:ℚ)/125000) E E)) (N 8863 120000 ((100013:ℚ)/100000) (N 8461 26318 ((200039:ℚ)/200000) E E) E)) (N 9283 120000 ((8001:ℚ)/8000) (N 9157 27780 ((500091:ℚ)/500000) (N 8893 71144 ((1000141:ℚ)/1000000) E E) (N 9241 28172 ((50009:ℚ)/50000) E E)) (N 9397 28574 ((1000177:ℚ)/1000000) (N 9343 120000 ((250031:ℚ)/250000) E E) E))) (N 10657 31252 ((500079:ℚ)/500000) (N 10267 30306 ((250041:ℚ)/250000) (N 9811 78488 ((15627:ℚ)/15625) (N 9661 120000 ((1000121:ℚ)/1000000) E E) (N 10111 120000 ((250029:ℚ)/250000) E E)) (N 10567 120000 ((62507:ℚ)/62500) (N 10333 120000 ((500057:ℚ)/500000) E E) E)) (N 11071 120000 ((1000107:ℚ)/1000000) (N 10753 120000 ((100011:ℚ)/100000) (N 10687 120000 ((1000111:ℚ)/1000000) E E) (N 11047 32261 ((1000153:ℚ)/1000000) E E)) (N 11131 120000 ((1000107:ℚ)/1000000) (N 11083 88664 ((1000113:ℚ)/1000000) E E) E))))) (N 16381 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11593 120000 ((1000103:ℚ)/1000000) (N 11527 32789 ((250037:ℚ)/250000) (N 11383 120000 ((200021:ℚ)/200000) E E) (N 11551 120000 ((125013:ℚ)/125000) E E)) (N 12343 120000 ((500049:ℚ)/500000) (N 12007 120000 ((10001:ℚ)/10000) E E) E)) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15583 120000 ((1000081:ℚ)/1000000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) (N 15373 120000 ((500041:ℚ)/500000) E E)) (N 16033 120000 ((12501:ℚ)/12500) (N 15607 120000 ((1000081:ℚ)/1000000) E E) E)))) (N 22093 120000 ((500031:ℚ)/500000) (N 18523 120000 ((1000071:ℚ)/1000000) (N 17623 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) (N 16411 120000 ((500039:ℚ)/500000) E E) (N 17467 120000 ((500037:ℚ)/500000) E E)) (N 18481 120000 ((1000071:ℚ)/1000000) (N 18313 120000 ((125009:ℚ)/125000) E E) E)) (N 20533 120000 ((500033:ℚ)/500000) (N 20023 120000 ((1000067:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) E E) (N 20107 40214 ((10054:ℚ)/10053) E E)) (N 21313 120000 ((15626:ℚ)/15625) (N 20743 120000 ((200013:ℚ)/200000) E E) E))) (N 26293 120000 ((200011:ℚ)/200000) (N 23977 120000 ((1000059:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) (N 22573 120000 ((1000061:ℚ)/1000000) E E) (N 23053 120000 ((1000061:ℚ)/1000000) E E)) (N 25183 120000 ((1000057:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) (N 27763 120000 ((1000053:ℚ)/1000000) E E) (N 29023 120000 ((250013:ℚ)/250000) E E)) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_181a : checkWTreeK [11,17,19,181] [] 1 23 true false false false wt_181a wt_181a = true := by decide +kernel

open CaseTreeK in
private def tk_181a : CaseTreeK :=
  (B 23 (L 10 [1,11,17,19,23,121,181,187,209,253,289,323,361,391,437,529]) (B 29 (L 10 [1,11,17,19,29,121,181,187,209,289,319,323,361,493,551]) (B 31 (L 10 [1,11,17,19,31,121]) (B 37 (L 10 [1,11,17,19,37,121]) (B 41 (L 10 [1,11,17,19,41,121,181,187,209,289,323,361,451,697,779]) (B 43 (L 10 [1,11,17,19,43,121]) (B 47 (L 10 [1,11,17,19,47,121,181,187,209,289,323,361,517,799]) (B 53 (L 10 [1,11,17,19,53,121,181,187,209,289,323,361,583,901,1007,1331,1991,2057,2299,2809,3077,3179,3439]) (B 59 (L 10 [1,11,17,19,59,121,181,187,209,289,323,361,649]) (B 61 (L 10 [1,11,17,19,61,121,181,187,209,289,323,361,671]) (B 67 (L 10 [1,11,17,19,67,121]) (B 71 (L 10 [1,11,17,19,71,121,181,187,209,289,323,361,781]) (B 73 (L 10 [1,11,17,19,73,121,181,187,209,289,323,361]) (B 79 (L 10 [1,11,17,19,79,121,181,187,209,289,323,361,869,1331,1343,1501,1991,2057,2299,3077,3179,3439,3553,3971,4913,5491,6137,6241,6859,9559]) (B 83 (L 10 [1,11,17,19,83,121,181,187,209,289,323,361]) (B 89 (L 10 [1,11,17,19,89,121,181,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,97,121,181,187,209,289,323,361]) (B 101 (L 10 [1,11,17,19,101,121,181,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,103,121,181,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,107,121,181,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,109,121,181,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,113,121,181,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,121,127,181,187,209,289,323,361]) (L 10 [1,11,17,19,121,181,187,209,289,323,361,1331,1991,2057,2299,3077,3179,3439,3553,3971,4913,5491,6137,6859]))))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_181a : checkTreeK false false [11,17,19,181] [] true false false false wt_181a.lookup [] [13] true false false false false false [11,17,19,181] 23 tk_181a = true := by decide +kernel

open WTree in
private def wt_181b : WTree :=
  (N 5623 44984 ((1000223:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) (N 193 2680 ((1005933:ℚ)/1000000) (N 67 4101 ((1015421:ℚ)/1000000) (N 37 146 ((208273:ℚ)/200000) (N 13 185 ((34023:ℚ)/31250) (N 7 7 ((136092:ℚ)/109375) E E) (N 31 124 ((1049181:ℚ)/1000000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 3517 ((1023839:ℚ)/1000000) E E) E)) (N 151 6082 ((503477:ℚ)/500000) (N 103 1605 ((1010969:ℚ)/1000000) (N 73 7785 ((25349:ℚ)/25000) E E) (N 127 11302 ((1008053:ℚ)/1000000) E E)) (N 163 2493 ((1006943:ℚ)/1000000) (N 157 548 ((1010057:ℚ)/1000000) E E) E))) (N 367 1404 ((251039:ℚ)/250000) (N 283 18184 ((250911:ℚ)/250000) (N 271 956 ((201159:ℚ)/200000) (N 211 820 ((503599:ℚ)/500000) E E) (N 277 15387 ((1003741:ℚ)/1000000) E E)) (N 331 841 ((502707:ℚ)/500000) (N 313 4285 ((62729:ℚ)/62500) E E) E)) (N 457 20108 ((62643:ℚ)/62500) (N 397 20836 ((125327:ℚ)/125000) (N 373 22474 ((1002771:ℚ)/1000000) E E) (N 421 28172 ((1002447:ℚ)/1000000) E E)) (N 523 23012 ((501:ℚ)/500) (N 463 34262 ((1002219:ℚ)/1000000) E E) E)))) (N 1087 93482 ((500471:ℚ)/500000) (N 733 32252 ((1001427:ℚ)/1000000) (N 631 33901 ((250411:ℚ)/250000) (N 577 2265 ((1002619:ℚ)/1000000) (N 547 2092 ((1002787:ℚ)/1000000) E E) (N 607 2307 ((1002517:ℚ)/1000000) E E)) (N 691 2280 ((1002327:ℚ)/1000000) (N 661 2301 ((200477:ℚ)/200000) E E) E)) (N 907 38464 ((200231:ℚ)/200000) (N 787 35090 ((62583:ℚ)/62500) (N 751 10872 ((250379:ℚ)/250000) E E) (N 823 60902 ((31289:ℚ)/31250) E E)) (N 1033 13160 ((1001121:ℚ)/1000000) (N 991 13989 ((1001153:ℚ)/1000000) E E) E))) (N 1321 17860 ((100087:ℚ)/100000) (N 1291 49058 ((62551:ℚ)/62500) (N 1153 120000 ((250221:ℚ)/250000) (N 1093 48093 ((1000957:ℚ)/1000000) E E) (N 1213 46094 ((250217:ℚ)/250000) E E)) (N 1303 57333 ((1000803:ℚ)/1000000) (N 1297 4437 ((1001223:ℚ)/1000000) E E) E)) (N 1423 19050 ((125101:ℚ)/125000) (N 1381 13074 ((500439:ℚ)/500000) (N 1327 42464 ((1000801:ℚ)/1000000) E E) E) (N 1471 55898 ((250179:ℚ)/250000) (N 1447 63668 ((1000723:ℚ)/1000000) E E) E))))) (N 3631 116193 ((1000293:ℚ)/1000000) (N 2593 30772 ((1000451:ℚ)/1000000) (N 2143 94292 ((125061:ℚ)/125000) (N 1783 120000 ((500289:ℚ)/500000) (N 1627 6156 ((50047:ℚ)/50000) (N 1597 99014 ((1000647:ℚ)/1000000) E E) (N 1747 55904 ((1000609:ℚ)/1000000) E E)) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1801 16396 ((500339:ℚ)/500000) E E) E)) (N 2383 104852 ((1000439:ℚ)/1000000) (N 2221 7095 ((1000733:ℚ)/1000000) (N 2203 27030 ((62533:ℚ)/62500) E E) (N 2311 5040 ((100083:ℚ)/100000) E E)) (N 2551 9392 ((500303:ℚ)/500000) (N 2503 29853 ((1000467:ℚ)/1000000) E E) E))) (N 3343 120000 ((250079:ℚ)/250000) (N 3001 33901 ((1000393:ℚ)/1000000) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) E E) (N 2887 92384 ((1000369:ℚ)/1000000) E E)) (N 3253 120000 ((40013:ℚ)/40000) (N 3181 7877 ((1000569:ℚ)/1000000) E E) E)) (N 3433 120000 ((250077:ℚ)/250000) (N 3391 12124 ((50023:ℚ)/50000) (N 3361 120000 ((200063:ℚ)/200000) E E) E) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) E)))) (N 4483 35864 ((1000279:ℚ)/1000000) (N 3967 12661 ((1000411:ℚ)/1000000) (N 3727 120000 ((200057:ℚ)/200000) (N 3673 39218 ((250081:ℚ)/250000) (N 3637 120000 ((250073:ℚ)/250000) E E) (N 3697 13160 ((1000423:ℚ)/1000000) E E)) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) E)) (N 4327 120000 ((125031:ℚ)/125000) (N 4201 120000 ((200051:ℚ)/200000) (N 4027 14187 ((100039:ℚ)/100000) E E) (N 4231 10259 ((62527:ℚ)/62500) E E)) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) E))) (N 5023 120000 ((125027:ℚ)/125000) (N 4663 120000 ((125029:ℚ)/125000) (N 4621 11114 ((1000397:ℚ)/1000000) (N 4597 120000 ((200047:ℚ)/200000) E E) (N 4657 120000 ((125029:ℚ)/125000) E E)) (N 4993 120000 ((1000217:ℚ)/1000000) (N 4831 16531 ((1000329:ℚ)/1000000) E E) E)) (N 5281 120000 ((1000207:ℚ)/1000000) (N 5167 17546 ((250077:ℚ)/250000) (N 5101 120000 ((1000213:ℚ)/1000000) E E) E) (N 5503 120000 ((1000199:ℚ)/1000000) (N 5323 120000 ((200041:ℚ)/200000) E E) E)))))) (N 11287 32789 ((20003:ℚ)/20000) (N 8053 120000 ((1000141:ℚ)/1000000) (N 7207 120000 ((250039:ℚ)/250000) (N 6361 20836 ((500127:ℚ)/500000) (N 6007 120000 ((125023:ℚ)/125000) (N 5791 46328 ((125027:ℚ)/125000) (N 5737 120000 ((1000191:ℚ)/1000000) E E) (N 5881 120000 ((1000187:ℚ)/1000000) E E)) (N 6277 20621 ((1000257:ℚ)/1000000) (N 6247 120000 ((1000177:ℚ)/1000000) E E) E)) (N 6907 120000 ((500081:ℚ)/500000) (N 6763 120000 ((200033:ℚ)/200000) (N 6367 120000 ((500087:ℚ)/500000) E E) (N 6781 120000 ((200033:ℚ)/200000) E E)) (N 6991 55929 ((1000179:ℚ)/1000000) (N 6961 22474 ((1000233:ℚ)/1000000) E E) E))) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7411 14822 ((3706:ℚ)/3705) (N 7333 120000 ((500077:ℚ)/500000) (N 7213 120000 ((250039:ℚ)/250000) E E) (N 7393 120000 ((125019:ℚ)/125000) E E)) (N 7687 24393 ((1000213:ℚ)/1000000) (N 7561 15122 ((3781:ℚ)/3780) E E) E)) (N 7933 63464 ((500079:ℚ)/500000) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7873 62985 ((1000159:ℚ)/1000000) E E) E) (N 8017 25002 ((200041:ℚ)/200000) (N 7963 63704 ((1000157:ℚ)/1000000) E E) E)))) (N 9661 120000 ((1000121:ℚ)/1000000) (N 8893 71144 ((1000141:ℚ)/1000000) (N 8461 26318 ((200039:ℚ)/200000) (N 8263 66104 ((125019:ℚ)/125000) (N 8191 25644 ((1000201:ℚ)/1000000) E E) (N 8431 67448 ((1000149:ℚ)/1000000) E E)) (N 8887 120000 ((100013:ℚ)/100000) (N 8863 120000 ((100013:ℚ)/100000) E E) E)) (N 9343 120000 ((250031:ℚ)/250000) (N 9241 28172 ((50009:ℚ)/50000) (N 9157 27780 ((500091:ℚ)/500000) E E) (N 9283 120000 ((8001:ℚ)/8000) E E)) (N 9613 120000 ((1000121:ℚ)/1000000) (N 9397 28574 ((1000177:ℚ)/1000000) E E) E))) (N 10687 120000 ((1000111:ℚ)/1000000) (N 10333 120000 ((500057:ℚ)/500000) (N 10111 120000 ((250029:ℚ)/250000) (N 9811 78488 ((15627:ℚ)/15625) E E) (N 10267 30306 ((250041:ℚ)/250000) E E)) (N 10657 31252 ((500079:ℚ)/500000) (N 10567 120000 ((62507:ℚ)/62500) E E) E)) (N 11071 120000 ((1000107:ℚ)/1000000) (N 11047 32261 ((1000153:ℚ)/1000000) (N 10753 120000 ((100011:ℚ)/100000) E E) E) (N 11131 120000 ((1000107:ℚ)/1000000) (N 11083 88664 ((1000113:ℚ)/1000000) E E) E))))) (N 16411 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11593 120000 ((1000103:ℚ)/1000000) (N 11527 32789 ((250037:ℚ)/250000) (N 11383 120000 ((200021:ℚ)/200000) E E) (N 11551 120000 ((125013:ℚ)/125000) E E)) (N 12343 120000 ((500049:ℚ)/500000) (N 12007 120000 ((10001:ℚ)/10000) E E) E)) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15373 120000 ((500041:ℚ)/500000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) E) (N 16381 120000 ((500039:ℚ)/500000) (N 16033 120000 ((12501:ℚ)/12500) E E) E)))) (N 22573 120000 ((1000061:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) (N 18313 120000 ((125009:ℚ)/125000) (N 17467 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) E E) (N 17623 120000 ((500037:ℚ)/500000) E E)) (N 18523 120000 ((1000071:ℚ)/1000000) (N 18481 120000 ((1000071:ℚ)/1000000) E E) E)) (N 20743 120000 ((200013:ℚ)/200000) (N 20107 40214 ((10054:ℚ)/10053) (N 20023 120000 ((1000067:ℚ)/1000000) E E) (N 20533 120000 ((500033:ℚ)/500000) E E)) (N 22093 120000 ((500031:ℚ)/500000) (N 21313 120000 ((15626:ℚ)/15625) E E) E))) (N 27763 120000 ((1000053:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) (N 23053 120000 ((1000061:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) E E) (N 23977 120000 ((1000059:ℚ)/1000000) E E)) (N 26293 120000 ((200011:ℚ)/200000) (N 25183 120000 ((1000057:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 29023 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) E E) E) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_181b : checkWTreeK [11,17,19,181] [241,967] 1 23 true false true false wt_181b wt_181b = true := by decide +kernel

open CaseTreeK in
private def tk_181b : CaseTreeK :=
  (B 23 (L 10 [1,11,17,19,23,121,181,187,209,253,289,323,361,391,437,529]) (B 29 (L 10 [1,11,17,19,29,121,181,187,209,289,319,323,361,493,551]) (B 31 (L 10 [1,11,17,19,31,121]) (B 37 (L 10 [1,11,17,19,37,121]) (B 41 (L 10 [1,11,17,19,41,121,181,187,209,289,323,361,451,697,779]) (B 43 (L 10 [1,11,17,19,43,121]) (B 47 (L 10 [1,11,17,19,47,121,181,187,209,289,323,361,517,799]) (B 53 (L 10 [1,11,17,19,53,121,181,187,209,289,323,361,583,901,1007,1331,1991,2057,2299,2809,3077,3179,3439]) (B 59 (L 10 [1,11,17,19,59,121,181,187,209,289,323,361,649]) (B 61 (L 10 [1,11,17,19,61,121,181,187,209,289,323,361,671]) (B 67 (L 10 [1,11,17,19,67,121]) (B 71 (L 10 [1,11,17,19,71,121,181,187,209,289,323,361,781]) (B 73 (L 10 [1,11,17,19,73,121,181,187,209,289,323,361]) (B 79 (L 10 [1,11,17,19,79,121,181,187,209,289,323,361,869,1331,1343,1501,1991,2057,2299,3077,3179,3439,3553,3971,4913,5491,6137,6241,6859,9559]) (B 83 (L 10 [1,11,17,19,83,121,181,187,209,289,323,361]) (B 89 (L 10 [1,11,17,19,89,121,181,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,97,121,181,187,209,289,323,361]) (B 101 (L 10 [1,11,17,19,101,121,181,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,103,121,181,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,107,121,181,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,109,121,181,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,113,121,181,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,121,127,181,187,209,289,323,361]) (L 10 [1,11,17,19,121,181,187,209,289,323,361,1331,1991,2057,2299,3077,3179,3439,3553,3971,4913,5491,6137,6859]))))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_181b : checkTreeK false false [11,17,19,181] [241,967] true false true false wt_181b.lookup [241,967] [13] false false false false false false [11,17,19,181] 23 tk_181b = true := by decide +kernel

open WTree in
private def wt_c3a : WTree :=
  (N 5281 120000 ((1000207:ℚ)/1000000) (N 1447 63668 ((1000723:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) (N 241 10992 ((1004333:ℚ)/1000000) (N 73 7785 ((25349:ℚ)/25000) (N 37 146 ((208273:ℚ)/200000) (N 13 951 ((539597:ℚ)/500000) (N 7 7 ((539597:ℚ)/437500) E E) (N 31 110 ((1051421:ℚ)/1000000) E E)) (N 61 939 ((254641:ℚ)/250000) (N 43 3517 ((1023839:ℚ)/1000000) E E) (N 67 4101 ((1015421:ℚ)/1000000) E E))) (N 163 2493 ((1006943:ℚ)/1000000) (N 151 6082 ((503477:ℚ)/500000) (N 127 11302 ((1008053:ℚ)/1000000) E E) (N 157 548 ((1010057:ℚ)/1000000) E E)) (N 211 820 ((503599:ℚ)/500000) (N 193 2680 ((1005933:ℚ)/1000000) E E) E))) (N 373 22474 ((1002771:ℚ)/1000000) (N 313 4285 ((62729:ℚ)/62500) (N 277 15387 ((1003741:ℚ)/1000000) (N 271 956 ((201159:ℚ)/200000) E E) (N 283 18184 ((250911:ℚ)/250000) E E)) (N 367 1404 ((251039:ℚ)/250000) (N 331 841 ((502707:ℚ)/500000) E E) E)) (N 463 34262 ((1002219:ℚ)/1000000) (N 421 28172 ((1002447:ℚ)/1000000) (N 397 20836 ((125327:ℚ)/125000) E E) (N 457 20108 ((62643:ℚ)/62500) E E)) (N 523 23012 ((501:ℚ)/500) (N 487 24694 ((200427:ℚ)/200000) E E) E)))) (N 967 3672 ((50079:ℚ)/50000) (N 691 2280 ((1002327:ℚ)/1000000) (N 607 2307 ((1002517:ℚ)/1000000) (N 571 5620 ((250527:ℚ)/250000) (N 547 2092 ((1002787:ℚ)/1000000) E E) (N 577 2265 ((1002619:ℚ)/1000000) E E)) (N 661 2301 ((200477:ℚ)/200000) (N 631 33901 ((250411:ℚ)/250000) E E) E)) (N 823 60902 ((31289:ℚ)/31250) (N 751 10872 ((250379:ℚ)/250000) (N 733 32252 ((1001427:ℚ)/1000000) E E) (N 787 35090 ((62583:ℚ)/62500) E E)) (N 907 38464 ((200231:ℚ)/200000) (N 883 38852 ((200237:ℚ)/200000) E E) E))) (N 1291 49058 ((62551:ℚ)/62500) (N 1093 48093 ((1000957:ℚ)/1000000) (N 1033 13160 ((1001121:ℚ)/1000000) (N 991 13989 ((1001153:ℚ)/1000000) E E) (N 1087 93482 ((500471:ℚ)/500000) E E)) (N 1213 46094 ((250217:ℚ)/250000) (N 1153 120000 ((250221:ℚ)/250000) E E) E)) (N 1327 42464 ((1000801:ℚ)/1000000) (N 1303 57333 ((1000803:ℚ)/1000000) (N 1297 4437 ((1001223:ℚ)/1000000) E E) (N 1321 17860 ((100087:ℚ)/100000) E E)) (N 1423 19050 ((125101:ℚ)/125000) (N 1381 13074 ((500439:ℚ)/500000) E E) E))))) (N 3433 120000 ((250077:ℚ)/250000) (N 2383 104852 ((1000439:ℚ)/1000000) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1627 6156 ((50047:ℚ)/50000) (N 1543 20411 ((1000747:ℚ)/1000000) (N 1471 55898 ((250179:ℚ)/250000) E E) (N 1597 99014 ((1000647:ℚ)/1000000) E E)) (N 1783 120000 ((500289:ℚ)/500000) (N 1747 55904 ((1000609:ℚ)/1000000) E E) (N 1801 16396 ((500339:ℚ)/500000) E E))) (N 2203 27030 ((62533:ℚ)/62500) (N 1951 24694 ((500297:ℚ)/500000) (N 1933 73454 ((200109:ℚ)/200000) E E) (N 2143 94292 ((125061:ℚ)/125000) E E)) (N 2311 5040 ((100083:ℚ)/100000) (N 2221 7095 ((1000733:ℚ)/1000000) E E) E))) (N 2887 92384 ((1000369:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) (N 2551 9392 ((500303:ℚ)/500000) (N 2503 29853 ((1000467:ℚ)/1000000) E E) (N 2593 30772 ((1000451:ℚ)/1000000) E E)) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2683 118052 ((100039:ℚ)/100000) E E) E)) (N 3343 120000 ((250079:ℚ)/250000) (N 3181 7877 ((1000569:ℚ)/1000000) (N 3001 33901 ((1000393:ℚ)/1000000) E E) (N 3253 120000 ((40013:ℚ)/40000) E E)) (N 3391 12124 ((50023:ℚ)/50000) (N 3361 120000 ((200063:ℚ)/200000) E E) E)))) (N 4327 120000 ((125031:ℚ)/125000) (N 3727 120000 ((200057:ℚ)/200000) (N 3637 120000 ((250073:ℚ)/250000) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) (N 3631 116193 ((1000293:ℚ)/1000000) E E)) (N 3697 13160 ((1000423:ℚ)/1000000) (N 3673 39218 ((250081:ℚ)/250000) E E) E)) (N 4027 14187 ((100039:ℚ)/100000) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) (N 3967 12661 ((1000411:ℚ)/1000000) E E)) (N 4231 10259 ((62527:ℚ)/62500) (N 4201 120000 ((200051:ℚ)/200000) E E) E))) (N 4657 120000 ((125029:ℚ)/125000) (N 4567 14601 ((250089:ℚ)/250000) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) (N 4483 35864 ((1000279:ℚ)/1000000) E E)) (N 4621 11114 ((1000397:ℚ)/1000000) (N 4597 120000 ((200047:ℚ)/200000) E E) E)) (N 5023 120000 ((125027:ℚ)/125000) (N 4831 16531 ((1000329:ℚ)/1000000) (N 4663 120000 ((125029:ℚ)/125000) E E) (N 4993 120000 ((1000217:ℚ)/1000000) E E)) (N 5167 17546 ((250077:ℚ)/250000) (N 5101 120000 ((1000213:ℚ)/1000000) E E) E)))))) (N 11131 120000 ((1000107:ℚ)/1000000) (N 8017 25002 ((200041:ℚ)/200000) (N 6961 22474 ((1000233:ℚ)/1000000) (N 6247 120000 ((1000177:ℚ)/1000000) (N 5737 120000 ((1000191:ℚ)/1000000) (N 5503 120000 ((1000199:ℚ)/1000000) (N 5323 120000 ((200041:ℚ)/200000) E E) (N 5623 44984 ((1000223:ℚ)/1000000) E E)) (N 5881 120000 ((1000187:ℚ)/1000000) (N 5791 46328 ((125027:ℚ)/125000) E E) (N 6007 120000 ((125023:ℚ)/125000) E E))) (N 6763 120000 ((200033:ℚ)/200000) (N 6361 20836 ((500127:ℚ)/500000) (N 6277 20621 ((1000257:ℚ)/1000000) E E) (N 6367 120000 ((500087:ℚ)/500000) E E)) (N 6907 120000 ((500081:ℚ)/500000) (N 6781 120000 ((200033:ℚ)/200000) E E) E))) (N 7561 15122 ((3781:ℚ)/3780) (N 7333 120000 ((500077:ℚ)/500000) (N 7207 120000 ((250039:ℚ)/250000) (N 6991 55929 ((1000179:ℚ)/1000000) E E) (N 7213 120000 ((250039:ℚ)/250000) E E)) (N 7411 14822 ((3706:ℚ)/3705) (N 7393 120000 ((125019:ℚ)/125000) E E) E)) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7687 24393 ((1000213:ℚ)/1000000) E E) (N 7873 62985 ((1000159:ℚ)/1000000) E E)) (N 7963 63704 ((1000157:ℚ)/1000000) (N 7933 63464 ((500079:ℚ)/500000) E E) E)))) (N 9397 28574 ((1000177:ℚ)/1000000) (N 8887 120000 ((100013:ℚ)/100000) (N 8431 67448 ((1000149:ℚ)/1000000) (N 8191 25644 ((1000201:ℚ)/1000000) (N 8053 120000 ((1000141:ℚ)/1000000) E E) (N 8263 66104 ((125019:ℚ)/125000) E E)) (N 8863 120000 ((100013:ℚ)/100000) (N 8461 26318 ((200039:ℚ)/200000) E E) E)) (N 9241 28172 ((50009:ℚ)/50000) (N 9133 73064 ((1000137:ℚ)/1000000) (N 8893 71144 ((1000141:ℚ)/1000000) E E) (N 9157 27780 ((500091:ℚ)/500000) E E)) (N 9343 120000 ((250031:ℚ)/250000) (N 9283 120000 ((8001:ℚ)/8000) E E) E))) (N 10567 120000 ((62507:ℚ)/62500) (N 10111 120000 ((250029:ℚ)/250000) (N 9661 120000 ((1000121:ℚ)/1000000) (N 9613 120000 ((1000121:ℚ)/1000000) E E) (N 9811 78488 ((15627:ℚ)/15625) E E)) (N 10333 120000 ((500057:ℚ)/500000) (N 10267 30306 ((250041:ℚ)/250000) E E) E)) (N 11047 32261 ((1000153:ℚ)/1000000) (N 10687 120000 ((1000111:ℚ)/1000000) (N 10657 31252 ((500079:ℚ)/500000) E E) (N 10753 120000 ((100011:ℚ)/100000) E E)) (N 11083 88664 ((1000113:ℚ)/1000000) (N 11071 120000 ((1000107:ℚ)/1000000) E E) E))))) (N 16381 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11551 120000 ((125013:ℚ)/125000) (N 11383 120000 ((200021:ℚ)/200000) (N 11287 32789 ((20003:ℚ)/20000) E E) (N 11527 32789 ((250037:ℚ)/250000) E E)) (N 12007 120000 ((10001:ℚ)/10000) (N 11593 120000 ((1000103:ℚ)/1000000) E E) (N 12343 120000 ((500049:ℚ)/500000) E E))) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15583 120000 ((1000081:ℚ)/1000000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) (N 15373 120000 ((500041:ℚ)/500000) E E)) (N 16033 120000 ((12501:ℚ)/12500) (N 15607 120000 ((1000081:ℚ)/1000000) E E) E)))) (N 22093 120000 ((500031:ℚ)/500000) (N 18523 120000 ((1000071:ℚ)/1000000) (N 17623 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) (N 16411 120000 ((500039:ℚ)/500000) E E) (N 17467 120000 ((500037:ℚ)/500000) E E)) (N 18481 120000 ((1000071:ℚ)/1000000) (N 18313 120000 ((125009:ℚ)/125000) E E) E)) (N 20533 120000 ((500033:ℚ)/500000) (N 20023 120000 ((1000067:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) E E) (N 20107 40214 ((10054:ℚ)/10053) E E)) (N 21313 120000 ((15626:ℚ)/15625) (N 20743 120000 ((200013:ℚ)/200000) E E) E))) (N 26293 120000 ((200011:ℚ)/200000) (N 23977 120000 ((1000059:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) (N 22573 120000 ((1000061:ℚ)/1000000) E E) (N 23053 120000 ((1000061:ℚ)/1000000) E E)) (N 25183 120000 ((1000057:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) (N 27763 120000 ((1000053:ℚ)/1000000) E E) (N 29023 120000 ((250013:ℚ)/250000) E E)) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_c3a : checkWTreeK [11,17,19] [103] 2 23 true false false false wt_c3a wt_c3a = true := by decide +kernel

open CaseTreeK in
private def tk_c3a : CaseTreeK :=
  (B 23 (B 29 (L 10 [1,11,17,19,23,29,121,187,209,253,289,319,323,361,391,437,493,529,551,667]) (B 31 (L 10 [1,11,17,19,23,31,121]) (B 37 (L 10 [1,11,17,19,23,37,121]) (B 41 (L 10 [1,11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779]) (B 43 (L 10 [1,11,17,19,23,43,121]) (B 47 (L 10 [1,11,17,19,23,47,121,187,209,253,289,323,361,391,437,517,529,799]) (B 53 (L 10 [1,11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583]) (B 59 (L 10 [1,11,17,19,23,59,121,187,209,253,289,323,361,391,437,529,649]) (B 67 (L 10 [1,11,17,19,23,67,121]) (B 71 (L 10 [1,11,17,19,23,71,121,187,209,253,289,323,361,391,437,529,781]) (B 73 (L 10 [1,11,17,19,23,73,121,187,209,253,289,323,361,391,437,529]) (B 79 (L 10 [1,11,17,19,23,79,121,187,209,253,289,323,361,391,437,529]) (B 83 (L 10 [1,11,17,19,23,83,121,187,209,253,289,323,361,391,437,529]) (L 12 [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,10051,12167,14641,22627,25289,30613,34969,39083])))))))))))))) (B 29 (B 31 (L 10 [1,11,17,19,29,31,121]) (B 37 (L 10 [1,11,17,19,29,37,121]) (B 41 (L 10 [1,11,17,19,29,41,121,187,209,289,319,323,361,451,493,551,697,779]) (B 43 (L 10 [1,11,17,19,29,43,121]) (B 47 (L 10 [1,11,17,19,29,47,121,187,209,289,319,323,361,493,517,551,799]) (B 53 (L 10 [1,11,17,19,29,53,121,187,209,289,319,323,361,493,551,583]) (B 59 (L 10 [1,11,17,19,29,59,121,187,209,289,319,323,361,493,551,649]) (B 67 (L 10 [1,11,17,19,29,67,121]) (B 71 (L 10 [1,11,17,19,29,71,121,187,209,289,319,323,361,493,551,781]) (B 73 (L 10 [1,11,17,19,29,73,121,187,209,289,319,323,361,493,551]) (B 79 (L 10 [1,11,17,19,29,79,121,187,209,289,319,323,361,493,551]) (L 10 [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469])))))))))))) (B 31 (L 10 [1,11,17,19,31,121,187,209,289,323,341,361,527,589,961,1331,2057,2299,3179,3553,3751,3971,4913,5491,5797,6137,6479,6859,8959,10013,10571,11191]) (B 37 (L 10 [1,11,17,19,37,121,187,209,289,323,361,407,629,703]) (B 41 (B 43 (L 10 [1,11,17,19,41,43,121]) (B 47 (L 10 [1,11,17,19,41,47,121,187,209,289,323,361,451,517,697,779,799]) (B 53 (L 10 [1,11,17,19,41,53,121,187,209,289,323,361,451,583,697,779]) (B 59 (L 10 [1,11,17,19,41,59,121,187,209,289,323,361,451,649,697,779]) (B 67 (L 10 [1,11,17,19,41,67,121]) (B 71 (L 10 [1,11,17,19,41,71,121,187,209,289,323,361,451,697,779,781]) (B 73 (L 10 [1,11,17,19,41,73,121,187,209,289,323,361,451,697,779]) (B 79 (L 10 [1,11,17,19,41,79,121,187,209,289,323,361,451,697,779,869,1331,1343,1501,1681,2057,2299,3179,3239]) (B 83 (L 10 [1,11,17,19,41,83,121,187,209,289,323,361,451,697,779]) (B 89 (L 10 [1,11,17,19,41,89,121,187,209,289,323,361,451,697,779]) (L 12 [1,11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243,14641,14801,18491,22627,25289,28577,31939,34969,39083,43681,54043,54571,60401,67507,68921,75449,83521,84337,93347,94259]))))))))))) (B 43 (L 10 [1,11,17,19,43,121,187,209,289,323,361,473,731]) (B 47 (B 53 (L 10 [1,11,17,19,47,53,121,187,209,289,323,361,517,583,799]) (B 59 (L 10 [1,11,17,19,47,59,121,187,209,289,323,361,517,649,799]) (B 67 (L 10 [1,11,17,19,47,67,121]) (B 71 (L 10 [1,11,17,19,47,71,121,187,209,289,323,361,517,781,799]) (L 12 [1,11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823,13583,14641,15181,16967,22627,24299,25289,34969,37553,39083]))))) (B 53 (B 59 (L 10 [1,11,17,19,53,59,121,187,209,289,323,361,583,649]) (B 67 (L 10 [1,11,17,19,53,67,121]) (B 71 (L 10 [1,11,17,19,53,71,121,187,209,289,323,361,583,781]) (B 73 (L 10 [1,11,17,19,53,73,121,187,209,289,323,361,583]) (B 79 (L 10 [1,11,17,19,53,79,121,187,209,289,323,361,583,869,901,1007,1331,1343,1501,2057,2299,2809,3179]) (B 83 (L 10 [1,11,17,19,53,83,121,187,209,289,323,361,583]) (B 89 (L 10 [1,11,17,19,53,89,121,187,209,289,323,361,583]) (B 97 (L 10 [1,11,17,19,53,97,121,187,209,289,323,361,583]) (L 10 [1,11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,11077]))))))))) (B 59 (B 67 (L 10 [1,11,17,19,59,67,121]) (L 10 [1,11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331])) (B 67 (L 10 [1,11,17,19,67,121,187,209,289,323,361,737]) (B 71 (L 12 [1,11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277,14641,14839,20519,22627,22933,25289,25631,34969,39083]) (B 73 (L 10 [1,11,17,19,73,121,187,209,289,323,361,803,1241,1331,1387,2057,2299,3179]) (B 79 (B 83 (L 10 [1,11,17,19,79,83,121,187,209,289,323,361,869,913,1331,1343,1411,1501,1577,2057,2299,3179]) (B 89 (L 10 [1,11,17,19,79,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,79,97,121,187,209,289,323,361]) (B 101 (L 10 [1,11,17,19,79,101,121,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,79,103,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,79,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,79,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,79,113,121,187,209,289,323,361]) (L 12 [1,11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559,14641,14773,16511,22627,22831,25289,25517,28519,34969,39083,43681,54043,60401,67507,68651,75449,83521,93347]))))))))) (B 83 (L 10 [1,11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057,2299,3179,3553,3971,4913,5491,6137,6859,6889,10043]) (B 89 (L 10 [1,11,17,19,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,101,121,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,103,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,121,127]) (L 10 [1,11,17,19,121,187,209,289,323,361,1331,2057,2299,3179])))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_c3a : checkTreeK false false [11,17,19] [103] true false false false wt_c3a.lookup [] [13,61,181] true false false true false false [11,17,19] 23 tk_c3a = true := by decide +kernel

open WTree in
private def wt_c3b : WTree :=
  (N 5503 120000 ((1000199:ℚ)/1000000) (N 1471 55898 ((250179:ℚ)/250000) (N 547 2092 ((1002787:ℚ)/1000000) (N 211 820 ((503599:ℚ)/500000) (N 67 4101 ((1015421:ℚ)/1000000) (N 37 146 ((208273:ℚ)/200000) (N 13 951 ((539597:ℚ)/500000) (N 7 7 ((539597:ℚ)/437500) E E) (N 31 124 ((1049181:ℚ)/1000000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 3517 ((1023839:ℚ)/1000000) E E) E)) (N 157 548 ((1010057:ℚ)/1000000) (N 127 11302 ((1008053:ℚ)/1000000) (N 73 7785 ((25349:ℚ)/25000) E E) (N 151 6082 ((503477:ℚ)/500000) E E)) (N 193 2680 ((1005933:ℚ)/1000000) (N 163 2493 ((1006943:ℚ)/1000000) E E) E))) (N 373 22474 ((1002771:ℚ)/1000000) (N 313 4285 ((62729:ℚ)/62500) (N 277 15387 ((1003741:ℚ)/1000000) (N 271 956 ((201159:ℚ)/200000) E E) (N 283 18184 ((250911:ℚ)/250000) E E)) (N 367 1404 ((251039:ℚ)/250000) (N 331 841 ((502707:ℚ)/500000) E E) E)) (N 463 34262 ((1002219:ℚ)/1000000) (N 421 28172 ((1002447:ℚ)/1000000) (N 397 20836 ((125327:ℚ)/125000) E E) (N 457 20108 ((62643:ℚ)/62500) E E)) (N 541 8067 ((1002097:ℚ)/1000000) (N 523 23012 ((501:ℚ)/500) E E) E)))) (N 1033 13160 ((1001121:ℚ)/1000000) (N 733 32252 ((1001427:ℚ)/1000000) (N 631 33901 ((250411:ℚ)/250000) (N 577 2265 ((1002619:ℚ)/1000000) (N 571 5620 ((250527:ℚ)/250000) E E) (N 607 2307 ((1002517:ℚ)/1000000) E E)) (N 691 2280 ((1002327:ℚ)/1000000) (N 661 2301 ((200477:ℚ)/200000) E E) E)) (N 883 38852 ((200237:ℚ)/200000) (N 787 35090 ((62583:ℚ)/62500) (N 751 10872 ((250379:ℚ)/250000) E E) (N 823 60902 ((31289:ℚ)/31250) E E)) (N 991 13989 ((1001153:ℚ)/1000000) (N 907 38464 ((200231:ℚ)/200000) E E) E))) (N 1303 57333 ((1000803:ℚ)/1000000) (N 1213 46094 ((250217:ℚ)/250000) (N 1093 48093 ((1000957:ℚ)/1000000) (N 1087 93482 ((500471:ℚ)/500000) E E) (N 1153 120000 ((250221:ℚ)/250000) E E)) (N 1297 4437 ((1001223:ℚ)/1000000) (N 1291 49058 ((62551:ℚ)/62500) E E) E)) (N 1381 13074 ((500439:ℚ)/500000) (N 1327 42464 ((1000801:ℚ)/1000000) (N 1321 17860 ((100087:ℚ)/100000) E E) E) (N 1447 63668 ((1000723:ℚ)/1000000) (N 1423 19050 ((125101:ℚ)/125000) E E) E))))) (N 3631 116193 ((1000293:ℚ)/1000000) (N 2551 9392 ((500303:ℚ)/500000) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1747 55904 ((1000609:ℚ)/1000000) (N 1597 99014 ((1000647:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) E E) (N 1627 6156 ((50047:ℚ)/50000) E E)) (N 1801 16396 ((500339:ℚ)/500000) (N 1783 120000 ((500289:ℚ)/500000) E E) E)) (N 2311 5040 ((100083:ℚ)/100000) (N 2203 27030 ((62533:ℚ)/62500) (N 2143 94292 ((125061:ℚ)/125000) E E) (N 2221 7095 ((1000733:ℚ)/1000000) E E)) (N 2503 29853 ((1000467:ℚ)/1000000) (N 2383 104852 ((1000439:ℚ)/1000000) E E) E))) (N 3253 120000 ((40013:ℚ)/40000) (N 2887 92384 ((1000369:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) (N 2593 30772 ((1000451:ℚ)/1000000) E E) (N 2767 120000 ((1000379:ℚ)/1000000) E E)) (N 3181 7877 ((1000569:ℚ)/1000000) (N 3001 33901 ((1000393:ℚ)/1000000) E E) E)) (N 3433 120000 ((250077:ℚ)/250000) (N 3361 120000 ((200063:ℚ)/200000) (N 3343 120000 ((250079:ℚ)/250000) E E) (N 3391 12124 ((50023:ℚ)/50000) E E)) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) E)))) (N 4483 35864 ((1000279:ℚ)/1000000) (N 3967 12661 ((1000411:ℚ)/1000000) (N 3727 120000 ((200057:ℚ)/200000) (N 3673 39218 ((250081:ℚ)/250000) (N 3637 120000 ((250073:ℚ)/250000) E E) (N 3697 13160 ((1000423:ℚ)/1000000) E E)) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) E)) (N 4327 120000 ((125031:ℚ)/125000) (N 4201 120000 ((200051:ℚ)/200000) (N 4027 14187 ((100039:ℚ)/100000) E E) (N 4231 10259 ((62527:ℚ)/62500) E E)) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) E))) (N 4993 120000 ((1000217:ℚ)/1000000) (N 4657 120000 ((125029:ℚ)/125000) (N 4597 120000 ((200047:ℚ)/200000) (N 4567 14601 ((250089:ℚ)/250000) E E) (N 4621 11114 ((1000397:ℚ)/1000000) E E)) (N 4831 16531 ((1000329:ℚ)/1000000) (N 4663 120000 ((125029:ℚ)/125000) E E) E)) (N 5167 17546 ((250077:ℚ)/250000) (N 5101 120000 ((1000213:ℚ)/1000000) (N 5023 120000 ((125027:ℚ)/125000) E E) E) (N 5323 120000 ((200041:ℚ)/200000) (N 5281 120000 ((1000207:ℚ)/1000000) E E) E)))))) (N 11131 120000 ((1000107:ℚ)/1000000) (N 8053 120000 ((1000141:ℚ)/1000000) (N 6991 55929 ((1000179:ℚ)/1000000) (N 6277 20621 ((1000257:ℚ)/1000000) (N 5881 120000 ((1000187:ℚ)/1000000) (N 5737 120000 ((1000191:ℚ)/1000000) (N 5623 44984 ((1000223:ℚ)/1000000) E E) (N 5791 46328 ((125027:ℚ)/125000) E E)) (N 6247 120000 ((1000177:ℚ)/1000000) (N 6007 120000 ((125023:ℚ)/125000) E E) E)) (N 6781 120000 ((200033:ℚ)/200000) (N 6367 120000 ((500087:ℚ)/500000) (N 6361 20836 ((500127:ℚ)/500000) E E) (N 6763 120000 ((200033:ℚ)/200000) E E)) (N 6961 22474 ((1000233:ℚ)/1000000) (N 6907 120000 ((500081:ℚ)/500000) E E) E))) (N 7687 24393 ((1000213:ℚ)/1000000) (N 7393 120000 ((125019:ℚ)/125000) (N 7213 120000 ((250039:ℚ)/250000) (N 7207 120000 ((250039:ℚ)/250000) E E) (N 7333 120000 ((500077:ℚ)/500000) E E)) (N 7561 15122 ((3781:ℚ)/3780) (N 7411 14822 ((3706:ℚ)/3705) E E) E)) (N 7933 63464 ((500079:ℚ)/500000) (N 7873 62985 ((1000159:ℚ)/1000000) (N 7717 120000 ((1000147:ℚ)/1000000) E E) (N 7927 120000 ((1000143:ℚ)/1000000) E E)) (N 8017 25002 ((200041:ℚ)/200000) (N 7963 63704 ((1000157:ℚ)/1000000) E E) E)))) (N 9613 120000 ((1000121:ℚ)/1000000) (N 8893 71144 ((1000141:ℚ)/1000000) (N 8461 26318 ((200039:ℚ)/200000) (N 8263 66104 ((125019:ℚ)/125000) (N 8191 25644 ((1000201:ℚ)/1000000) E E) (N 8431 67448 ((1000149:ℚ)/1000000) E E)) (N 8887 120000 ((100013:ℚ)/100000) (N 8863 120000 ((100013:ℚ)/100000) E E) E)) (N 9283 120000 ((8001:ℚ)/8000) (N 9157 27780 ((500091:ℚ)/500000) (N 9133 73064 ((1000137:ℚ)/1000000) E E) (N 9241 28172 ((50009:ℚ)/50000) E E)) (N 9397 28574 ((1000177:ℚ)/1000000) (N 9343 120000 ((250031:ℚ)/250000) E E) E))) (N 10657 31252 ((500079:ℚ)/500000) (N 10267 30306 ((250041:ℚ)/250000) (N 9811 78488 ((15627:ℚ)/15625) (N 9661 120000 ((1000121:ℚ)/1000000) E E) (N 10111 120000 ((250029:ℚ)/250000) E E)) (N 10567 120000 ((62507:ℚ)/62500) (N 10333 120000 ((500057:ℚ)/500000) E E) E)) (N 11047 32261 ((1000153:ℚ)/1000000) (N 10753 120000 ((100011:ℚ)/100000) (N 10687 120000 ((1000111:ℚ)/1000000) E E) E) (N 11083 88664 ((1000113:ℚ)/1000000) (N 11071 120000 ((1000107:ℚ)/1000000) E E) E))))) (N 16411 120000 ((500039:ℚ)/500000) (N 13183 120000 ((1000093:ℚ)/1000000) (N 12343 120000 ((500049:ℚ)/500000) (N 11551 120000 ((125013:ℚ)/125000) (N 11383 120000 ((200021:ℚ)/200000) (N 11287 32789 ((20003:ℚ)/20000) E E) (N 11527 32789 ((250037:ℚ)/250000) E E)) (N 12007 120000 ((10001:ℚ)/10000) (N 11593 120000 ((1000103:ℚ)/1000000) E E) E)) (N 12703 120000 ((31253:ℚ)/31250) (N 12511 120000 ((1000097:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) E E) (N 12553 120000 ((1000097:ℚ)/1000000) E E)) (N 13147 36366 ((250033:ℚ)/250000) (N 12721 120000 ((31253:ℚ)/31250) E E) E))) (N 14431 120000 ((500043:ℚ)/500000) (N 14173 113384 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) (N 13567 120000 ((1000091:ℚ)/1000000) E E) (N 13921 120000 ((1000089:ℚ)/1000000) E E)) (N 14407 38464 ((500061:ℚ)/500000) (N 14347 120000 ((1000087:ℚ)/1000000) E E) E)) (N 15373 120000 ((500041:ℚ)/500000) (N 14821 29642 ((7411:ℚ)/7410) (N 14551 38464 ((1000121:ℚ)/1000000) E E) (N 15121 30242 ((7561:ℚ)/7560) E E)) (N 16381 120000 ((500039:ℚ)/500000) (N 16033 120000 ((12501:ℚ)/12500) E E) E)))) (N 22573 120000 ((1000061:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) (N 18313 120000 ((125009:ℚ)/125000) (N 17467 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) E E) (N 17623 120000 ((500037:ℚ)/500000) E E)) (N 18523 120000 ((1000071:ℚ)/1000000) (N 18481 120000 ((1000071:ℚ)/1000000) E E) E)) (N 20743 120000 ((200013:ℚ)/200000) (N 20107 40214 ((10054:ℚ)/10053) (N 20023 120000 ((1000067:ℚ)/1000000) E E) (N 20533 120000 ((500033:ℚ)/500000) E E)) (N 22093 120000 ((500031:ℚ)/500000) (N 21313 120000 ((15626:ℚ)/15625) E E) E))) (N 27763 120000 ((1000053:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) (N 23053 120000 ((1000061:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) E E) (N 23977 120000 ((1000059:ℚ)/1000000) E E)) (N 26293 120000 ((200011:ℚ)/200000) (N 25183 120000 ((1000057:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 29023 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) E E) E) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_c3b : checkWTreeK [11,17,19] [103,241,967] 2 23 true false true false wt_c3b wt_c3b = true := by decide +kernel

open CaseTreeK in
private def tk_c3b : CaseTreeK :=
  (B 23 (B 29 (L 10 [1,11,17,19,23,29,121,187,209,253,289,319,323,361,391,437,493,529,551,667]) (B 31 (L 10 [1,11,17,19,23,31,121]) (B 37 (L 10 [1,11,17,19,23,37,121]) (B 41 (L 10 [1,11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779]) (B 43 (L 10 [1,11,17,19,23,43,121]) (B 47 (L 10 [1,11,17,19,23,47,121,187,209,253,289,323,361,391,437,517,529,799]) (B 53 (L 10 [1,11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583]) (B 59 (L 10 [1,11,17,19,23,59,121,187,209,253,289,323,361,391,437,529,649]) (B 67 (L 10 [1,11,17,19,23,67,121]) (B 71 (L 10 [1,11,17,19,23,71,121,187,209,253,289,323,361,391,437,529,781]) (B 73 (L 10 [1,11,17,19,23,73,121,187,209,253,289,323,361,391,437,529]) (B 79 (L 10 [1,11,17,19,23,79,121,187,209,253,289,323,361,391,437,529]) (B 83 (L 10 [1,11,17,19,23,83,121,187,209,253,289,323,361,391,437,529]) (L 12 [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,10051,12167,14641,22627,25289,30613,34969,39083,43681,47311,52877,54043,60401,64009,67507,73117,75449,81719,83521,91333,93347,98923])))))))))))))) (B 29 (B 31 (L 10 [1,11,17,19,29,31,121]) (B 37 (L 10 [1,11,17,19,29,37,121]) (B 41 (L 10 [1,11,17,19,29,41,121,187,209,289,319,323,361,451,493,551,697,779]) (B 43 (L 10 [1,11,17,19,29,43,121]) (B 47 (L 10 [1,11,17,19,29,47,121,187,209,289,319,323,361,493,517,551,799]) (B 53 (L 10 [1,11,17,19,29,53,121,187,209,289,319,323,361,493,551,583]) (B 59 (L 10 [1,11,17,19,29,59,121,187,209,289,319,323,361,493,551,649]) (B 67 (L 10 [1,11,17,19,29,67,121]) (B 71 (L 10 [1,11,17,19,29,71,121,187,209,289,319,323,361,493,551,781]) (B 73 (L 10 [1,11,17,19,29,73,121,187,209,289,319,323,361,493,551]) (B 79 (L 10 [1,11,17,19,29,79,121,187,209,289,319,323,361,493,551]) (L 10 [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469])))))))))))) (B 31 (L 10 [1,11,17,19,31,121,187,209,289,323,341,361,527,589,961,1331,2057,2299,3179,3553,3751,3971,4913,5491,5797,6137,6479,6859,8959,10013,10571,11191]) (B 37 (L 10 [1,11,17,19,37,121,187,209,289,323,361,407,629,703]) (B 41 (B 43 (L 10 [1,11,17,19,41,43,121]) (B 47 (L 10 [1,11,17,19,41,47,121,187,209,289,323,361,451,517,697,779,799]) (B 53 (L 10 [1,11,17,19,41,53,121,187,209,289,323,361,451,583,697,779]) (B 59 (L 10 [1,11,17,19,41,59,121,187,209,289,323,361,451,649,697,779]) (B 67 (L 10 [1,11,17,19,41,67,121]) (B 71 (L 10 [1,11,17,19,41,71,121,187,209,289,323,361,451,697,779,781]) (B 73 (L 10 [1,11,17,19,41,73,121,187,209,289,323,361,451,697,779]) (B 79 (L 10 [1,11,17,19,41,79,121,187,209,289,323,361,451,697,779,869,1331,1343,1501,1681,2057,2299,3179,3239]) (B 83 (L 10 [1,11,17,19,41,83,121,187,209,289,323,361,451,697,779]) (B 89 (L 10 [1,11,17,19,41,89,121,187,209,289,323,361,451,697,779]) (B 97 (L 10 [1,11,17,19,41,97,121,187,209,289,323,361,451,697,779]) (L 10 [1,11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243])))))))))))) (B 43 (L 10 [1,11,17,19,43,121,187,209,289,323,361,473,731]) (B 47 (B 53 (L 10 [1,11,17,19,47,53,121,187,209,289,323,361,517,583,799]) (B 59 (L 10 [1,11,17,19,47,59,121,187,209,289,323,361,517,649,799]) (B 67 (L 10 [1,11,17,19,47,67,121]) (B 71 (L 10 [1,11,17,19,47,71,121,187,209,289,323,361,517,781,799]) (L 12 [1,11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823,13583,14641,15181,16967,22627,24299,25289,34969,37553,39083]))))) (B 53 (B 59 (L 10 [1,11,17,19,53,59,121,187,209,289,323,361,583,649]) (B 67 (L 10 [1,11,17,19,53,67,121]) (B 71 (L 10 [1,11,17,19,53,71,121,187,209,289,323,361,583,781]) (B 73 (L 10 [1,11,17,19,53,73,121,187,209,289,323,361,583]) (B 79 (L 10 [1,11,17,19,53,79,121,187,209,289,323,361,583,869,901,1007,1331,1343,1501,2057,2299,2809,3179]) (B 83 (L 10 [1,11,17,19,53,83,121,187,209,289,323,361,583]) (B 89 (L 10 [1,11,17,19,53,89,121,187,209,289,323,361,583]) (B 97 (L 10 [1,11,17,19,53,97,121,187,209,289,323,361,583]) (L 10 [1,11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,11077]))))))))) (B 59 (B 67 (L 10 [1,11,17,19,59,67,121]) (L 10 [1,11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331])) (B 67 (L 10 [1,11,17,19,67,121,187,209,289,323,361,737]) (B 71 (L 12 [1,11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277,14641,14839,20519,22627,22933,25289,25631,34969,39083]) (B 73 (L 10 [1,11,17,19,73,121,187,209,289,323,361,803,1241,1331,1387,2057,2299,3179]) (B 79 (B 83 (L 10 [1,11,17,19,79,83,121,187,209,289,323,361,869,913,1331,1343,1411,1501,1577,2057,2299,3179]) (B 89 (L 10 [1,11,17,19,79,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,79,97,121,187,209,289,323,361]) (B 101 (L 10 [1,11,17,19,79,101,121,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,79,103,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,79,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,79,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,79,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,79,121,127]) (L 10 [1,11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559])))))))))) (B 83 (L 10 [1,11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057,2299,3179,3553,3971,4913,5491,6137,6859,6889,10043]) (B 89 (L 10 [1,11,17,19,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,101,121,187,209,289,323,361]) (B 103 (L 10 [1,11,17,19,103,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,121,127]) (L 10 [1,11,17,19,121,187,209,289,323,361,1331,2057,2299,3179])))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_c3b : checkTreeK false false [11,17,19] [103,241,967] true false true false wt_c3b.lookup [241,967] [13,61,181] false false false true false false [11,17,19] 23 tk_c3b = true := by decide +kernel

open WTree in
private def wt_c4a : WTree :=
  (N 5323 120000 ((200041:ℚ)/200000) (N 1471 55898 ((250179:ℚ)/250000) (N 523 23012 ((501:ℚ)/500) (N 211 820 ((503599:ℚ)/500000) (N 73 7785 ((25349:ℚ)/25000) (N 37 146 ((208273:ℚ)/200000) (N 13 7 ((7076783:ℚ)/6500000) (N 7 7 ((1010969:ℚ)/812500) E E) (N 31 110 ((1051421:ℚ)/1000000) E E)) (N 61 939 ((254641:ℚ)/250000) (N 43 3517 ((1023839:ℚ)/1000000) E E) (N 67 4101 ((1015421:ℚ)/1000000) E E))) (N 157 548 ((1010057:ℚ)/1000000) (N 127 11302 ((1008053:ℚ)/1000000) (N 103 1605 ((1010969:ℚ)/1000000) E E) (N 151 6082 ((503477:ℚ)/500000) E E)) (N 193 2680 ((1005933:ℚ)/1000000) (N 163 2493 ((1006943:ℚ)/1000000) E E) E))) (N 367 1404 ((251039:ℚ)/250000) (N 283 18184 ((250911:ℚ)/250000) (N 271 956 ((201159:ℚ)/200000) (N 241 10992 ((1004333:ℚ)/1000000) E E) (N 277 15387 ((1003741:ℚ)/1000000) E E)) (N 331 841 ((502707:ℚ)/500000) (N 313 4285 ((62729:ℚ)/62500) E E) E)) (N 457 20108 ((62643:ℚ)/62500) (N 397 20836 ((125327:ℚ)/125000) (N 373 22474 ((1002771:ℚ)/1000000) E E) (N 421 28172 ((1002447:ℚ)/1000000) E E)) (N 487 24694 ((200427:ℚ)/200000) (N 463 34262 ((1002219:ℚ)/1000000) E E) E)))) (N 991 13989 ((1001153:ℚ)/1000000) (N 691 2280 ((1002327:ℚ)/1000000) (N 607 2307 ((1002517:ℚ)/1000000) (N 547 2092 ((1002787:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) E E) (N 577 2265 ((1002619:ℚ)/1000000) E E)) (N 661 2301 ((200477:ℚ)/200000) (N 631 33901 ((250411:ℚ)/250000) E E) E)) (N 823 60902 ((31289:ℚ)/31250) (N 751 10872 ((250379:ℚ)/250000) (N 733 32252 ((1001427:ℚ)/1000000) E E) (N 787 35090 ((62583:ℚ)/62500) E E)) (N 967 3672 ((50079:ℚ)/50000) (N 907 38464 ((200231:ℚ)/200000) E E) E))) (N 1297 4437 ((1001223:ℚ)/1000000) (N 1153 120000 ((250221:ℚ)/250000) (N 1087 93482 ((500471:ℚ)/500000) (N 1033 13160 ((1001121:ℚ)/1000000) E E) (N 1093 48093 ((1000957:ℚ)/1000000) E E)) (N 1291 49058 ((62551:ℚ)/62500) (N 1213 46094 ((250217:ℚ)/250000) E E) E)) (N 1381 13074 ((500439:ℚ)/500000) (N 1321 17860 ((100087:ℚ)/100000) (N 1303 57333 ((1000803:ℚ)/1000000) E E) (N 1327 42464 ((1000801:ℚ)/1000000) E E)) (N 1447 63668 ((1000723:ℚ)/1000000) (N 1423 19050 ((125101:ℚ)/125000) E E) E))))) (N 3433 120000 ((250077:ℚ)/250000) (N 2383 104852 ((1000439:ℚ)/1000000) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1747 55904 ((1000609:ℚ)/1000000) (N 1597 99014 ((1000647:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) E E) (N 1627 6156 ((50047:ℚ)/50000) E E)) (N 1801 16396 ((500339:ℚ)/500000) (N 1783 120000 ((500289:ℚ)/500000) E E) E)) (N 2203 27030 ((62533:ℚ)/62500) (N 1951 24694 ((500297:ℚ)/500000) (N 1933 73454 ((200109:ℚ)/200000) E E) (N 2143 94292 ((125061:ℚ)/125000) E E)) (N 2311 5040 ((100083:ℚ)/100000) (N 2221 7095 ((1000733:ℚ)/1000000) E E) E))) (N 2887 92384 ((1000369:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) (N 2551 9392 ((500303:ℚ)/500000) (N 2503 29853 ((1000467:ℚ)/1000000) E E) (N 2593 30772 ((1000451:ℚ)/1000000) E E)) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2683 118052 ((100039:ℚ)/100000) E E) E)) (N 3343 120000 ((250079:ℚ)/250000) (N 3181 7877 ((1000569:ℚ)/1000000) (N 3001 33901 ((1000393:ℚ)/1000000) E E) (N 3253 120000 ((40013:ℚ)/40000) E E)) (N 3391 12124 ((50023:ℚ)/50000) (N 3361 120000 ((200063:ℚ)/200000) E E) E)))) (N 4327 120000 ((125031:ℚ)/125000) (N 3727 120000 ((200057:ℚ)/200000) (N 3637 120000 ((250073:ℚ)/250000) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) (N 3631 116193 ((1000293:ℚ)/1000000) E E)) (N 3697 13160 ((1000423:ℚ)/1000000) (N 3673 39218 ((250081:ℚ)/250000) E E) E)) (N 4027 14187 ((100039:ℚ)/100000) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) (N 3967 12661 ((1000411:ℚ)/1000000) E E)) (N 4231 10259 ((62527:ℚ)/62500) (N 4201 120000 ((200051:ℚ)/200000) E E) E))) (N 4663 120000 ((125029:ℚ)/125000) (N 4597 120000 ((200047:ℚ)/200000) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) (N 4483 35864 ((1000279:ℚ)/1000000) E E)) (N 4657 120000 ((125029:ℚ)/125000) (N 4621 11114 ((1000397:ℚ)/1000000) E E) E)) (N 5101 120000 ((1000213:ℚ)/1000000) (N 4993 120000 ((1000217:ℚ)/1000000) (N 4831 16531 ((1000329:ℚ)/1000000) E E) (N 5023 120000 ((125027:ℚ)/125000) E E)) (N 5281 120000 ((1000207:ℚ)/1000000) (N 5167 17546 ((250077:ℚ)/250000) E E) E)))))) (N 11287 32789 ((20003:ℚ)/20000) (N 8017 25002 ((200041:ℚ)/200000) (N 6961 22474 ((1000233:ℚ)/1000000) (N 6247 120000 ((1000177:ℚ)/1000000) (N 5791 46328 ((125027:ℚ)/125000) (N 5623 44984 ((1000223:ℚ)/1000000) (N 5503 120000 ((1000199:ℚ)/1000000) E E) (N 5737 120000 ((1000191:ℚ)/1000000) E E)) (N 6007 120000 ((125023:ℚ)/125000) (N 5881 120000 ((1000187:ℚ)/1000000) E E) E)) (N 6763 120000 ((200033:ℚ)/200000) (N 6361 20836 ((500127:ℚ)/500000) (N 6277 20621 ((1000257:ℚ)/1000000) E E) (N 6367 120000 ((500087:ℚ)/500000) E E)) (N 6907 120000 ((500081:ℚ)/500000) (N 6781 120000 ((200033:ℚ)/200000) E E) E))) (N 7561 15122 ((3781:ℚ)/3780) (N 7333 120000 ((500077:ℚ)/500000) (N 7207 120000 ((250039:ℚ)/250000) (N 6991 55929 ((1000179:ℚ)/1000000) E E) (N 7213 120000 ((250039:ℚ)/250000) E E)) (N 7411 14822 ((3706:ℚ)/3705) (N 7393 120000 ((125019:ℚ)/125000) E E) E)) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7687 24393 ((1000213:ℚ)/1000000) E E) (N 7873 62985 ((1000159:ℚ)/1000000) E E)) (N 7963 63704 ((1000157:ℚ)/1000000) (N 7933 63464 ((500079:ℚ)/500000) E E) E)))) (N 9613 120000 ((1000121:ℚ)/1000000) (N 8887 120000 ((100013:ℚ)/100000) (N 8431 67448 ((1000149:ℚ)/1000000) (N 8191 25644 ((1000201:ℚ)/1000000) (N 8053 120000 ((1000141:ℚ)/1000000) E E) (N 8263 66104 ((125019:ℚ)/125000) E E)) (N 8863 120000 ((100013:ℚ)/100000) (N 8461 26318 ((200039:ℚ)/200000) E E) E)) (N 9283 120000 ((8001:ℚ)/8000) (N 9157 27780 ((500091:ℚ)/500000) (N 8893 71144 ((1000141:ℚ)/1000000) E E) (N 9241 28172 ((50009:ℚ)/50000) E E)) (N 9397 28574 ((1000177:ℚ)/1000000) (N 9343 120000 ((250031:ℚ)/250000) E E) E))) (N 10657 31252 ((500079:ℚ)/500000) (N 10267 30306 ((250041:ℚ)/250000) (N 9811 78488 ((15627:ℚ)/15625) (N 9661 120000 ((1000121:ℚ)/1000000) E E) (N 10111 120000 ((250029:ℚ)/250000) E E)) (N 10567 120000 ((62507:ℚ)/62500) (N 10333 120000 ((500057:ℚ)/500000) E E) E)) (N 11071 120000 ((1000107:ℚ)/1000000) (N 10753 120000 ((100011:ℚ)/100000) (N 10687 120000 ((1000111:ℚ)/1000000) E E) (N 11047 32261 ((1000153:ℚ)/1000000) E E)) (N 11131 120000 ((1000107:ℚ)/1000000) (N 11083 88664 ((1000113:ℚ)/1000000) E E) E))))) (N 16381 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11593 120000 ((1000103:ℚ)/1000000) (N 11527 32789 ((250037:ℚ)/250000) (N 11383 120000 ((200021:ℚ)/200000) E E) (N 11551 120000 ((125013:ℚ)/125000) E E)) (N 12343 120000 ((500049:ℚ)/500000) (N 12007 120000 ((10001:ℚ)/10000) E E) E)) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15583 120000 ((1000081:ℚ)/1000000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) (N 15373 120000 ((500041:ℚ)/500000) E E)) (N 16033 120000 ((12501:ℚ)/12500) (N 15607 120000 ((1000081:ℚ)/1000000) E E) E)))) (N 22093 120000 ((500031:ℚ)/500000) (N 18523 120000 ((1000071:ℚ)/1000000) (N 17623 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) (N 16411 120000 ((500039:ℚ)/500000) E E) (N 17467 120000 ((500037:ℚ)/500000) E E)) (N 18481 120000 ((1000071:ℚ)/1000000) (N 18313 120000 ((125009:ℚ)/125000) E E) E)) (N 20533 120000 ((500033:ℚ)/500000) (N 20023 120000 ((1000067:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) E E) (N 20107 40214 ((10054:ℚ)/10053) E E)) (N 21313 120000 ((15626:ℚ)/15625) (N 20743 120000 ((200013:ℚ)/200000) E E) E))) (N 26293 120000 ((200011:ℚ)/200000) (N 23977 120000 ((1000059:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) (N 22573 120000 ((1000061:ℚ)/1000000) E E) (N 23053 120000 ((1000061:ℚ)/1000000) E E)) (N 25183 120000 ((1000057:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) (N 27763 120000 ((1000053:ℚ)/1000000) E E) (N 29023 120000 ((250013:ℚ)/250000) E E)) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_c4a : checkWTreeK [11,17,19] [] 2 23 true true false false wt_c4a wt_c4a = true := by decide +kernel

open CaseTreeK in
private def tk_c4a : CaseTreeK :=
  (B 23 (B 29 (L 10 [1,11,17,19,23,29,121,187,209,253,289,319,323,361,391,437,493,529,551,667,841,1331,2057,2299,2783,3179]) (B 31 (L 10 [1,11,17,19,23,31,121]) (B 37 (L 10 [1,11,17,19,23,37,121]) (B 41 (L 10 [1,11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779,943,1331,1681,2057,2299,2783,3179,3553,3971,4301,4807,4913,4961,5491,5819,6137,6647,6859,7429,7667,8303,8569,8993,10051,10373,11849,12167,13243]) (B 43 (L 10 [1,11,17,19,23,43,121,187,209,253,289,323,361,391,437,473,529,731]) (B 47 (L 10 [1,11,17,19,23,47,121,187,209,253,289,323,361,391,437,517,529,799]) (B 53 (L 12 [1,11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583,901,1007,1219,1331,2057,2299,2783,2809,3179,3553,3971,4301,4807,4913,5491,5819,6137,6413,6647,6859,7429,8303,8993,9911,10051,11077,12167,13409,14641,15317,17119,19133,20723,22627,23161,25289,28037,30613,30899,34969,39083]) (B 59 (L 10 [1,11,17,19,23,59,121,187,209,253,289,323,361,391,437,529,649]) (B 67 (L 10 [1,11,17,19,23,67,121,187,209,253,289,323,361,391,437,529,737]) (B 71 (L 10 [1,11,17,19,23,71,121,187,209,253,289,323,361,391,437,529,781,1207,1331,1349,1633,2057,2299,2783,3179]) (B 73 (L 10 [1,11,17,19,23,73,121,187,209,253,289,323,361,391,437,529]) (B 79 (H 23 79) (B 83 (L 10 [1,11,17,19,23,83,121,187,209,253,289,323,361,391,437,529,913,1331,1411,1577,1909,2057,2299,2783,3179]) (B 89 (L 10 [1,11,17,19,23,89,121,187,209,253,289,323,361,391,437,529]) (B 97 (L 10 [1,11,17,19,23,97,121,187,209,253,289,323,361,391,437,529,1067,1331,1649,1843,2057,2231,2299,2783,3179]) (B 101 (L 10 [1,11,17,19,23,101,121,187,209,253,289,323,361,391,437,529]) (B 107 (L 10 [1,11,17,19,23,107,121,187,209,253,289,323,361,391,437,529]) (B 109 (L 10 [1,11,17,19,23,109,121,187,209,253,289,323,361,391,437,529]) (B 113 (L 10 [1,11,17,19,23,113,121,187,209,253,289,323,361,391,437,529]) (B 127 (L 10 [1,11,17,19,23,121,127,187,209,253,289,323,361,391,437,529]) (B 131 (L 10 [1,11,17,19,23,121,131,187,209,253,289,323,361,391,437,529]) (B 137 (L 10 [1,11,17,19,23,121,137,187,209,253,289,323,361,391,437,529]) (B 139 (L 10 [1,11,17,19,23,121,139,187,209,253,289,323,361,391,437,529]) (B 149 (L 10 [1,11,17,19,23,121,149,187,209,253,289,323,361,391,437,529]) (L 12 [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,10051,12167,14641,22627,25289,30613,34969,39083,43681,47311,52877,54043,60401,64009,67507,73117,75449,81719,83521,91333,93347,98923]))))))))))))))))))))))))) (B 29 (B 31 (L 10 [1,11,17,19,29,31,121]) (B 37 (L 10 [1,11,17,19,29,37,121]) (B 41 (L 10 [1,11,17,19,29,41,121,187,209,289,319,323,361,451,493,551,697,779,841,1189,1331,1681,2057,2299,3179,3509,3553,3971,4913,4961,5423,5491,6061,6137,6859,7667,8381,8569,9251,9367,10469,11849,13079,13243]) (B 43 (L 10 [1,11,17,19,29,43,121]) (B 47 (L 10 [1,11,17,19,29,47,121,187,209,289,319,323,361,493,517,551,799]) (B 53 (L 10 [1,11,17,19,29,53,121,187,209,289,319,323,361,493,551,583,841,901,1007,1331,1537,2057,2299,2809,3179]) (B 59 (L 10 [1,11,17,19,29,59,121,187,209,289,319,323,361,493,551,649]) (B 67 (L 10 [1,11,17,19,29,67,121,187,209,289,319,323,361,493,551,737]) (B 71 (L 10 [1,11,17,19,29,71,121,187,209,289,319,323,361,493,551,781]) (B 73 (L 10 [1,11,17,19,29,73,121,187,209,289,319,323,361,493,551]) (B 79 (H 29 79) (B 83 (L 10 [1,11,17,19,29,83,121,187,209,289,319,323,361,493,551,841,913,1331,1411,1577,2057,2299,2407,3179]) (B 89 (L 10 [1,11,17,19,29,89,121,187,209,289,319,323,361,493,551]) (B 97 (L 10 [1,11,17,19,29,97,121,187,209,289,319,323,361,493,551,841,1067,1331,1649,1843,2057,2299,2813,3179]) (B 101 (L 10 [1,11,17,19,29,101,121,187,209,289,319,323,361,493,551]) (B 107 (L 10 [1,11,17,19,29,107,121,187,209,289,319,323,361,493,551]) (B 109 (L 10 [1,11,17,19,29,109,121,187,209,289,319,323,361,493,551]) (B 113 (L 10 [1,11,17,19,29,113,121,187,209,289,319,323,361,493,551]) (B 127 (L 10 [1,11,17,19,29,121,127,187,209,289,319,323,361,493,551]) (L 12 [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469,14297,14641,15979,22627,24389,25289,34969,38599,39083])))))))))))))))))))) (B 31 (B 37 (L 10 [1,11,17,19,31,37,121]) (L 10 [1,11,17,19,31,121,187,209,289,323,341,361,527,589,961,1331,2057,2299,3179,3553,3751,3971,4913,5491,5797,6137,6479,6859,8959,10013,10571,11191])) (B 37 (B 41 (L 10 [1,11,17,19,37,41,121]) (L 10 [1,11,17,19,37,121,187,209,289,323,361,407,629,703,1331,1369,2057,2299,3179])) (B 41 (B 43 (L 10 [1,11,17,19,41,43,121]) (B 47 (L 10 [1,11,17,19,41,47,121,187,209,289,323,361,451,517,697,779,799,893,1331,1681,1927,2057,2209,2299,3179]) (B 53 (H 41 53) (B 59 (L 10 [1,11,17,19,41,59,121,187,209,289,323,361,451,649,697,779]) (B 67 (L 10 [1,11,17,19,41,67,121,187,209,289,323,361,451,697,737,779]) (B 71 (L 10 [1,11,17,19,41,71,121,187,209,289,323,361,451,697,779,781,1207,1331,1349,1681,2057,2299,2911,3179]) (B 73 (L 10 [1,11,17,19,41,73,121,187,209,289,323,361,451,697,779]) (B 79 T (B 83 (L 10 [1,11,17,19,41,83,121,187,209,289,323,361,451,697,779,913,1331,1411,1577,1681,2057,2299,3179,3403,3553,3971,4913,4961,5491,6137,6859,6889,7667,8569,10043,11849,13243]) (B 89 (L 10 [1,11,17,19,41,89,121,187,209,289,323,361,451,697,779]) (B 97 (L 10 [1,11,17,19,41,97,121,187,209,289,323,361,451,697,779,1067,1331,1649,1681,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,41,101,121,187,209,289,323,361,451,697,779]) (B 107 (L 10 [1,11,17,19,41,107,121,187,209,289,323,361,451,697,779]) (B 109 (L 10 [1,11,17,19,41,109,121,187,209,289,323,361,451,697,779]) (B 113 (L 10 [1,11,17,19,41,113,121,187,209,289,323,361,451,697,779]) (B 127 (L 10 [1,11,17,19,41,121,127,187,209,289,323,361,451,697,779]) (B 131 (L 10 [1,11,17,19,41,121,131,187,209,289,323,361,451,697,779]) (B 137 (L 10 [1,11,17,19,41,121,137,187,209,289,323,361,451,697,779]) (B 139 (L 10 [1,11,17,19,41,121,139,187,209,289,323,361,451,697,779,1331,1529,1681,2057,2299,2363,2641,3179]) (B 149 (L 10 [1,11,17,19,41,121,149,187,209,289,323,361,451,697,779]) (B 151 (L 10 [1,11,17,19,41,121,151,187,209,289,323,361,451,697,779]) (B 157 (L 10 [1,11,17,19,41,121,157,187,209,289,323,361,451,697,779]) (B 163 (L 10 [1,11,17,19,41,121,163,187,209,289,323,361,451,697,779]) (B 167 (L 10 [1,11,17,19,41,121,167,187,209,289,323,361,451,697,779]) (B 173 (L 10 [1,11,17,19,41,121,173,187,209,289,323,361,451,697,779]) (B 179 (L 10 [1,11,17,19,41,121,179,187,209,289,323,361,451,697,779]) (L 12 [1,11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243,14641,14801,18491,22627,25289,28577,31939,34969,39083]))))))))))))))))))))))))))) (B 43 (L 10 [1,11,17,19,43,121,187,209,289,323,361,473,731,817,1331,1849,2057,2299,3179]) (B 47 (B 53 (L 10 [1,11,17,19,47,53,121,187,209,289,323,361,517,583,799,893,901,1007,1331,2057,2209,2299,2491,2809,3179]) (B 59 (L 10 [1,11,17,19,47,59,121,187,209,289,323,361,517,649,799]) (B 67 (L 10 [1,11,17,19,47,67,121]) (B 71 (L 10 [1,11,17,19,47,71,121,187,209,289,323,361,517,781,799]) (B 73 (L 10 [1,11,17,19,47,73,121,187,209,289,323,361,517,799]) (B 79 (L 10 [1,11,17,19,47,79,121,187,209,289,323,361,517,799,869,893,1331,1343,1501,2057,2209,2299,3179,3553,3713,3971,4913,5491,5687,6137,6241,6859,8789,9559,9823,13583]) (B 83 (L 10 [1,11,17,19,47,83,121,187,209,289,323,361,517,799,893,913,1331,1411,1577,2057,2209,2299,3179]) (B 89 (L 10 [1,11,17,19,47,89,121,187,209,289,323,361,517,799]) (B 97 (L 10 [1,11,17,19,47,97,121,187,209,289,323,361,517,799]) (B 101 (L 10 [1,11,17,19,47,101,121,187,209,289,323,361,517,799]) (B 107 (L 10 [1,11,17,19,47,107,121,187,209,289,323,361,517,799]) (B 109 (L 10 [1,11,17,19,47,109,121,187,209,289,323,361,517,799]) (B 113 (L 10 [1,11,17,19,47,113,121,187,209,289,323,361,517,799]) (L 12 [1,11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823,13583,14641,15181,16967,22627,24299,25289,34969,37553,39083])))))))))))))) (B 53 (B 59 (L 10 [1,11,17,19,53,59,121,187,209,289,323,361,583,649,901,1003,1007,1121,1331,2057,2299,2809,3127,3179,3481]) (B 67 (L 10 [1,11,17,19,53,67,121]) (B 71 (L 10 [1,11,17,19,53,71,121,187,209,289,323,361,583,781,901,1007,1207,1331,1349,2057,2299,2809,3179]) (B 73 (L 10 [1,11,17,19,53,73,121,187,209,289,323,361,583]) (B 79 T (B 83 (L 10 [1,11,17,19,53,83,121,187,209,289,323,361,583,901,913,1007,1331,1411,1577,2057,2299,2809,3179,3553,3971,4399,4913,5491,6137,6413,6859,6889,9911,10043,11077]) (B 89 (L 10 [1,11,17,19,53,89,121,187,209,289,323,361,583,901,979,1007,1331,1513,1691,2057,2299,2809,3179]) (B 97 (L 10 [1,11,17,19,53,97,121,187,209,289,323,361,583,901,1007,1067,1331,1649,1843,2057,2299,2809,3179,3553,3971,4913,5141,5491,6137,6413,6859,9409,9911,11077,11737]) (B 101 (L 10 [1,11,17,19,53,101,121,187,209,289,323,361,583]) (B 107 (L 10 [1,11,17,19,53,107,121,187,209,289,323,361,583]) (B 109 (L 10 [1,11,17,19,53,109,121,187,209,289,323,361,583]) (B 113 (L 10 [1,11,17,19,53,113,121,187,209,289,323,361,583]) (B 127 (L 10 [1,11,17,19,53,121,127,187,209,289,323,361,583]) (B 131 (L 10 [1,11,17,19,53,121,131,187,209,289,323,361,583,901,1007,1331,1441,2057,2227,2299,2489,2809,3179]) (B 137 (L 10 [1,11,17,19,53,121,137,187,209,289,323,361,583,901,1007,1331,1507,2057,2299,2329,2603,2809,3179]) (B 139 (L 10 [1,11,17,19,53,121,139,187,209,289,323,361,583,901,1007,1331,1529,2057,2299,2363,2641,2809,3179]) (B 149 (L 10 [1,11,17,19,53,121,149,187,209,289,323,361,583]) (B 151 (L 10 [1,11,17,19,53,121,151,187,209,289,323,361,583]) (B 157 (L 10 [1,11,17,19,53,121,157,187,209,289,323,361,583,901,1007,1331,1727,2057,2299,2669,2809,2983,3179]) (B 163 (L 10 [1,11,17,19,53,121,163,187,209,289,323,361,583]) (B 167 (L 10 [1,11,17,19,53,121,167,187,209,289,323,361,583]) (B 173 (L 10 [1,11,17,19,53,121,173,187,209,289,323,361,583,901,1007,1331,1903,2057,2299,2809,2941,3179,3287]) (B 179 (L 10 [1,11,17,19,53,121,179,187,209,289,323,361,583]) (B 191 (L 10 [1,11,17,19,53,121,187,191,209,289,323,361,583]) (L 12 [1,11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,11077,14641,15317,17119,19133,22627,25289,30899,34969,39083]))))))))))))))))))))))))) (B 59 (B 67 (L 10 [1,11,17,19,59,67,121]) (B 71 (L 10 [1,11,17,19,59,71,121,187,209,289,323,361,649,781]) (B 73 (L 10 [1,11,17,19,59,73,121,187,209,289,323,361,649]) (B 79 (L 10 [1,11,17,19,59,79,121,187,209,289,323,361,649,869,1003,1121,1331,1343,1501,2057,2299,3179,3481]) (B 83 (L 10 [1,11,17,19,59,83,121,187,209,289,323,361,649]) (B 89 (L 10 [1,11,17,19,59,89,121,187,209,289,323,361,649]) (B 97 (L 10 [1,11,17,19,59,97,121,187,209,289,323,361,649]) (B 101 (L 10 [1,11,17,19,59,101,121,187,209,289,323,361,649]) (L 12 [1,11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331,14641,17051,19057,21299,22627,25289,34969,38291,39083,43681,54043,59177,60401,66139,67507,75449,78529,83521,93347]))))))))) (B 67 (L 10 [1,11,17,19,67,121,187,209,289,323,361,737]) (B 71 (B 73 (L 10 [1,11,17,19,71,73,121,187,209,289,323,361,781]) (B 79 (L 10 [1,11,17,19,71,79,121,187,209,289,323,361,781,869,1207,1331,1343,1349,1501,2057,2299,3179,3553,3971,4913,5041,5491,5609,6137,6241,6859,8591,9559,13277]) (B 83 (L 10 [1,11,17,19,71,83,121,187,209,289,323,361,781,913,1207,1331,1349,1411,1577,2057,2299,3179]) (B 89 (L 10 [1,11,17,19,71,89,121,187,209,289,323,361,781]) (B 97 (L 10 [1,11,17,19,71,97,121,187,209,289,323,361,781]) (B 101 (L 10 [1,11,17,19,71,101,121,187,209,289,323,361,781]) (B 107 (L 10 [1,11,17,19,71,107,121,187,209,289,323,361,781]) (B 109 (L 10 [1,11,17,19,71,109,121,187,209,289,323,361,781]) (B 113 (L 10 [1,11,17,19,71,113,121,187,209,289,323,361,781]) (B 127 (L 10 [1,11,17,19,71,121,127]) (L 10 [1,11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277]))))))))))) (B 73 (B 79 (L 10 [1,11,17,19,73,79,121,187,209,289,323,361,803,869,1241,1331,1343,1387,1501,2057,2299,3179]) (B 83 (L 10 [1,11,17,19,73,83,121,187,209,289,323,361]) (B 89 (L 10 [1,11,17,19,73,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,73,97,121,187,209,289,323,361]) (L 10 [1,11,17,19,73,121,187,209,289,323,361,803,1241,1331,1387,2057,2299,3179,3553,3971,4913,5329,5491,6137,6859,8833,13651]))))) (B 79 (B 83 (H 79 83) (B 89 (L 10 [1,11,17,19,79,89,121,187,209,289,323,361,869,979,1331,1343,1501,1513,1691,2057,2299,3179]) (B 97 (H 79 97) (B 101 (L 10 [1,11,17,19,79,101,121,187,209,289,323,361,869,1111,1331,1343,1501,1717,1919,2057,2299,3179]) (B 107 (L 10 [1,11,17,19,79,107,121,187,209,289,323,361,869,1177,1331,1343,1501,1819,2033,2057,2299,3179]) (B 109 (L 10 [1,11,17,19,79,109,121,187,209,289,323,361,869,1199,1331,1343,1501,1853,2057,2071,2299,3179]) (B 113 (L 10 [1,11,17,19,79,113,121,187,209,289,323,361,869,1243,1331,1343,1501,1921,2057,2147,2299,3179]) (B 127 (L 10 [1,11,17,19,79,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,79,121,131,187,209,289,323,361,869,1331,1343,1441,1501,2057,2227,2299,2489,3179]) (B 137 (L 10 [1,11,17,19,79,121,137,187,209,289,323,361,869,1331,1343,1501,1507,2057,2299,2329,2603,3179,3553,3971,4913,5491,6137,6241,6859,9559,10823]) (B 139 (L 12 [1,11,17,19,79,121,139,187,209,289,323,361,869,1331,1343,1501,1529,2057,2299,2363,2641,3179,3553,3971,4913,5491,6137,6241,6859,9559,10981,14641,14773,16511,16819,19321,22627,22831,25289,25517,25993,28519,29051,34969,39083]) (B 149 (L 10 [1,11,17,19,79,121,149,187,209,289,323,361,869,1331,1343,1501,1639,2057,2299,2533,2831,3179]) (B 151 (L 10 [1,11,17,19,79,121,151,187,209,289,323,361]) (B 157 (L 10 [1,11,17,19,79,121,157,187,209,289,323,361]) (B 163 (L 10 [1,11,17,19,79,121,163,187,209,289,323,361,869,1331,1343,1501,1793,2057,2299,2771,3097,3179]) (B 167 (L 10 [1,11,17,19,79,121,167,187,209,289,323,361,869,1331,1343,1501,1837,2057,2299,2839,3173,3179]) (B 173 (L 10 [1,11,17,19,79,121,173,187,209,289,323,361,869,1331,1343,1501,1903,2057,2299,2941,3179,3287,3553,3971,4913,5491,6137,6241,6859,9559,13667]) (B 179 (L 10 [1,11,17,19,79,121,179,187,209,289,323,361,869,1331,1343,1501,1969,2057,2299,3043,3179,3401]) (B 191 (L 10 [1,11,17,19,79,121,187,191,209,289,323,361,869,1331,1343,1501,2057,2101,2299,3179,3247]) (B 193 (L 10 [1,11,17,19,79,121,187,193,209,289,323,361,869,1331,1343,1501,2057,2123,2299,3179,3281]) (B 197 (L 10 [1,11,17,19,79,121,187,197,209,289,323,361,869,1331,1343,1501,2057,2167,2299,3179,3349]) (B 199 (L 10 [1,11,17,19,79,121,187,199,209,289,323,361,869,1331,1343,1501,2057,2189,2299,3179,3383,3553,3781,3971,4913,5491,6137,6241,6859,9559]) (B 211 (L 10 [1,11,17,19,79,121,187,209,211,289,323,361,869,1331,1343,1501,2057,2299,2321,3179,3553,3587,3971,4009,4913,5491,6137,6241,6859,9559]) (B 223 (L 10 [1,11,17,19,79,121,187,209,223,289,323,361,869,1331,1343,1501,2057,2299,2453,3179]) (B 227 (L 10 [1,11,17,19,79,121,187,209,227,289,323,361,869,1331,1343,1501,2057,2299,2497,3179]) (B 229 (L 10 [1,11,17,19,79,121,187,209,229,289,323,361,869,1331,1343,1501,2057,2299,2519,3179,3553,3893,3971,4351,4913,5491,6137,6241,6859,9559]) (B 233 (L 10 [1,11,17,19,79,121,187,209,233,289,323,361,869,1331,1343,1501,2057,2299,2563,3179]) (B 239 (L 10 [1,11,17,19,79,121,187,209,239,289,323,361,869,1331,1343,1501,2057,2299,2629,3179]) (B 241 (L 10 [1,11,17,19,79,121,187,209,241,289,323,361]) (B 251 (L 10 [1,11,17,19,79,121,187,209,251,289,323,361,869,1331,1343,1501,2057,2299,2761,3179]) (B 257 (L 10 [1,11,17,19,79,121,187,209,257,289,323,361,869,1331,1343,1501,2057,2299,2827,3179]) (B 263 (L 10 [1,11,17,19,79,121,187,209,263,289,323,361,869,1331,1343,1501,2057,2299,2893,3179]) (B 269 (L 10 [1,11,17,19,79,121,187,209,269,289,323,361,869,1331,1343,1501,2057,2299,2959,3179]) (B 271 (L 10 [1,11,17,19,79,121,187,209,271,289,323,361]) (B 277 (L 10 [1,11,17,19,79,121,187,209,277,289,323,361,869,1331,1343,1501,2057,2299,3047,3179]) (B 281 (L 10 [1,11,17,19,79,121,187,209,281,289,323,361,869,1331,1343,1501,2057,2299,3091,3179]) (B 283 (L 10 [1,11,17,19,79,121,187,209,283,289,323,361,869,1331,1343,1501,2057,2299,3113,3179]) (B 293 (L 10 [1,11,17,19,79,121,187,209,289,293,323,361,869,1331,1343,1501,2057,2299,3179,3223]) (B 307 (L 10 [1,11,17,19,79,121,187,209,289,307,323,361,869,1331,1343,1501,2057,2299,3179,3377,3553,3971,4913,5219,5491,5833,6137,6241,6859,9559]) (L 12 [1,11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559,14641,14773,16511,22627,22831,25289,25517,28519,34969,39083,43681,54043,60401,67507,68651,75449,83521,93347])))))))))))))))))))))))))))))))))))))))) (B 83 (B 89 (L 10 [1,11,17,19,83,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,83,97,121,187,209,289,323,361,913,1067,1331,1411,1577,1649,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,83,101,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,83,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,83,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,83,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,83,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,83,121,131,187,209,289,323,361]) (B 137 (L 10 [1,11,17,19,83,121,137,187,209,289,323,361]) (B 139 (L 10 [1,11,17,19,83,121,139,187,209,289,323,361,913,1331,1411,1529,1577,2057,2299,2363,2641,3179]) (L 12 [1,11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057,2299,3179,3553,3971,4913,5491,6137,6859,6889,10043,14641,15521,17347,22627,23987,25289,26809,29963,34969,39083,43681,54043,60401,67507,75449,75779,83521,93347]))))))))))) (B 89 (B 97 (L 10 [1,11,17,19,89,97,121,187,209,289,323,361]) (L 12 [1,11,17,19,89,121,187,209,289,323,361,979,1331,1513,1691,2057,2299,3179,3553,3971,4913,5491,6137,6859,7921,10769,14641,16643,18601,22627,25289,25721,28747,32129,34969,39083])) (B 97 (B 101 (L 10 [1,11,17,19,97,101,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,97,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,97,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,97,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,97,121,127]) (B 131 (L 10 [1,11,17,19,97,121,131,187,209,289,323,361]) (B 137 (L 10 [1,11,17,19,97,121,137,187,209,289,323,361]) (L 12 [1,11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843,2057,2299,3179,3553,3971,4913,5491,6137,6859,9409,11737,14641,18139,20273,22627,25289,28033,31331,34969,35017,39083])))))))) (B 101 (L 10 [1,11,17,19,101,121,187,209,289,323,361,1111,1331,1717,1919,2057,2299,3179,3553,3971,4913,5491,6137,6859,10201,12221]) (B 107 (L 10 [1,11,17,19,107,121,187,209,289,323,361,1177,1331,1819,2033,2057,2299,3179]) (B 109 (L 10 [1,11,17,19,109,121,187,209,289,323,361,1199,1331,1853,2057,2071,2299,3179]) (B 113 (L 10 [1,11,17,19,113,121,187,209,289,323,361,1243,1331,1921,2057,2147,2299,3179]) (B 127 (L 10 [1,11,17,19,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,121,131,187,209,289,323,361,1331,1441,2057,2227,2299,2489,3179]) (B 137 (L 10 [1,11,17,19,121,137,187,209,289,323,361,1331,1507,2057,2299,2329,2603,3179]) (B 139 (L 10 [1,11,17,19,121,139,187,209,289,323,361,1331,1529,2057,2299,2363,2641,3179]) (B 149 (L 10 [1,11,17,19,121,149,187,209,289,323,361]) (B 151 (L 10 [1,11,17,19,121,151,187,209,289,323,361]) (B 157 (L 10 [1,11,17,19,121,157,187,209,289,323,361]) (B 163 (L 10 [1,11,17,19,121,163,187,209,289,323,361]) (B 167 (L 10 [1,11,17,19,121,167,187,209,289,323,361]) (B 173 (L 10 [1,11,17,19,121,173,187,209,289,323,361]) (B 179 (L 10 [1,11,17,19,121,179,187,209,289,323,361]) (L 10 [1,11,17,19,121,187,209,289,323,361,1331,2057,2299,3179,3553,3971,4913,5491,6137,6859]))))))))))))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_c4a : checkTreeK true true [11,17,19] [] true true false false wt_c4a.lookup [] [13,61,103,181] true false false true false false [11,17,19] 23 tk_c4a = true := by decide +kernel

open WTree in
private def wt_c4b : WTree :=
  (N 5623 44984 ((1000223:ℚ)/1000000) (N 1543 20411 ((1000747:ℚ)/1000000) (N 541 8067 ((1002097:ℚ)/1000000) (N 193 2680 ((1005933:ℚ)/1000000) (N 67 4101 ((1015421:ℚ)/1000000) (N 37 146 ((208273:ℚ)/200000) (N 13 7 ((7076783:ℚ)/6500000) (N 7 7 ((1010969:ℚ)/812500) E E) (N 31 124 ((1049181:ℚ)/1000000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 3517 ((1023839:ℚ)/1000000) E E) E)) (N 151 6082 ((503477:ℚ)/500000) (N 103 1605 ((1010969:ℚ)/1000000) (N 73 7785 ((25349:ℚ)/25000) E E) (N 127 11302 ((1008053:ℚ)/1000000) E E)) (N 163 2493 ((1006943:ℚ)/1000000) (N 157 548 ((1010057:ℚ)/1000000) E E) E))) (N 367 1404 ((251039:ℚ)/250000) (N 283 18184 ((250911:ℚ)/250000) (N 271 956 ((201159:ℚ)/200000) (N 211 820 ((503599:ℚ)/500000) E E) (N 277 15387 ((1003741:ℚ)/1000000) E E)) (N 331 841 ((502707:ℚ)/500000) (N 313 4285 ((62729:ℚ)/62500) E E) E)) (N 457 20108 ((62643:ℚ)/62500) (N 397 20836 ((125327:ℚ)/125000) (N 373 22474 ((1002771:ℚ)/1000000) E E) (N 421 28172 ((1002447:ℚ)/1000000) E E)) (N 523 23012 ((501:ℚ)/500) (N 463 34262 ((1002219:ℚ)/1000000) E E) E)))) (N 1087 93482 ((500471:ℚ)/500000) (N 733 32252 ((1001427:ℚ)/1000000) (N 631 33901 ((250411:ℚ)/250000) (N 577 2265 ((1002619:ℚ)/1000000) (N 547 2092 ((1002787:ℚ)/1000000) E E) (N 607 2307 ((1002517:ℚ)/1000000) E E)) (N 691 2280 ((1002327:ℚ)/1000000) (N 661 2301 ((200477:ℚ)/200000) E E) E)) (N 907 38464 ((200231:ℚ)/200000) (N 787 35090 ((62583:ℚ)/62500) (N 751 10872 ((250379:ℚ)/250000) E E) (N 823 60902 ((31289:ℚ)/31250) E E)) (N 1033 13160 ((1001121:ℚ)/1000000) (N 991 13989 ((1001153:ℚ)/1000000) E E) E))) (N 1321 17860 ((100087:ℚ)/100000) (N 1291 49058 ((62551:ℚ)/62500) (N 1153 120000 ((250221:ℚ)/250000) (N 1093 48093 ((1000957:ℚ)/1000000) E E) (N 1213 46094 ((250217:ℚ)/250000) E E)) (N 1303 57333 ((1000803:ℚ)/1000000) (N 1297 4437 ((1001223:ℚ)/1000000) E E) E)) (N 1423 19050 ((125101:ℚ)/125000) (N 1381 13074 ((500439:ℚ)/500000) (N 1327 42464 ((1000801:ℚ)/1000000) E E) E) (N 1471 55898 ((250179:ℚ)/250000) (N 1447 63668 ((1000723:ℚ)/1000000) E E) E))))) (N 3631 116193 ((1000293:ℚ)/1000000) (N 2593 30772 ((1000451:ℚ)/1000000) (N 2143 94292 ((125061:ℚ)/125000) (N 1783 120000 ((500289:ℚ)/500000) (N 1627 6156 ((50047:ℚ)/50000) (N 1597 99014 ((1000647:ℚ)/1000000) E E) (N 1747 55904 ((1000609:ℚ)/1000000) E E)) (N 1831 120000 ((1000563:ℚ)/1000000) (N 1801 16396 ((500339:ℚ)/500000) E E) E)) (N 2383 104852 ((1000439:ℚ)/1000000) (N 2221 7095 ((1000733:ℚ)/1000000) (N 2203 27030 ((62533:ℚ)/62500) E E) (N 2311 5040 ((100083:ℚ)/100000) E E)) (N 2551 9392 ((500303:ℚ)/500000) (N 2503 29853 ((1000467:ℚ)/1000000) E E) E))) (N 3343 120000 ((250079:ℚ)/250000) (N 3001 33901 ((1000393:ℚ)/1000000) (N 2767 120000 ((1000379:ℚ)/1000000) (N 2671 120000 ((125049:ℚ)/125000) E E) (N 2887 92384 ((1000369:ℚ)/1000000) E E)) (N 3253 120000 ((40013:ℚ)/40000) (N 3181 7877 ((1000569:ℚ)/1000000) E E) E)) (N 3433 120000 ((250077:ℚ)/250000) (N 3391 12124 ((50023:ℚ)/50000) (N 3361 120000 ((200063:ℚ)/200000) E E) E) (N 3607 12823 ((500217:ℚ)/500000) (N 3571 120000 ((1000297:ℚ)/1000000) E E) E)))) (N 4483 35864 ((1000279:ℚ)/1000000) (N 3967 12661 ((1000411:ℚ)/1000000) (N 3727 120000 ((200057:ℚ)/200000) (N 3673 39218 ((250081:ℚ)/250000) (N 3637 120000 ((250073:ℚ)/250000) E E) (N 3697 13160 ((1000423:ℚ)/1000000) E E)) (N 3943 31544 ((500159:ℚ)/500000) (N 3823 120000 ((1000279:ℚ)/1000000) E E) E)) (N 4327 120000 ((125031:ℚ)/125000) (N 4201 120000 ((200051:ℚ)/200000) (N 4027 14187 ((100039:ℚ)/100000) E E) (N 4231 10259 ((62527:ℚ)/62500) E E)) (N 4447 14187 ((500183:ℚ)/500000) (N 4441 35528 ((500141:ℚ)/500000) E E) E))) (N 5023 120000 ((125027:ℚ)/125000) (N 4663 120000 ((125029:ℚ)/125000) (N 4621 11114 ((1000397:ℚ)/1000000) (N 4597 120000 ((200047:ℚ)/200000) E E) (N 4657 120000 ((125029:ℚ)/125000) E E)) (N 4993 120000 ((1000217:ℚ)/1000000) (N 4831 16531 ((1000329:ℚ)/1000000) E E) E)) (N 5281 120000 ((1000207:ℚ)/1000000) (N 5167 17546 ((250077:ℚ)/250000) (N 5101 120000 ((1000213:ℚ)/1000000) E E) E) (N 5503 120000 ((1000199:ℚ)/1000000) (N 5323 120000 ((200041:ℚ)/200000) E E) E)))))) (N 11287 32789 ((20003:ℚ)/20000) (N 8053 120000 ((1000141:ℚ)/1000000) (N 7207 120000 ((250039:ℚ)/250000) (N 6361 20836 ((500127:ℚ)/500000) (N 6007 120000 ((125023:ℚ)/125000) (N 5791 46328 ((125027:ℚ)/125000) (N 5737 120000 ((1000191:ℚ)/1000000) E E) (N 5881 120000 ((1000187:ℚ)/1000000) E E)) (N 6277 20621 ((1000257:ℚ)/1000000) (N 6247 120000 ((1000177:ℚ)/1000000) E E) E)) (N 6907 120000 ((500081:ℚ)/500000) (N 6763 120000 ((200033:ℚ)/200000) (N 6367 120000 ((500087:ℚ)/500000) E E) (N 6781 120000 ((200033:ℚ)/200000) E E)) (N 6991 55929 ((1000179:ℚ)/1000000) (N 6961 22474 ((1000233:ℚ)/1000000) E E) E))) (N 7717 120000 ((1000147:ℚ)/1000000) (N 7411 14822 ((3706:ℚ)/3705) (N 7333 120000 ((500077:ℚ)/500000) (N 7213 120000 ((250039:ℚ)/250000) E E) (N 7393 120000 ((125019:ℚ)/125000) E E)) (N 7687 24393 ((1000213:ℚ)/1000000) (N 7561 15122 ((3781:ℚ)/3780) E E) E)) (N 7933 63464 ((500079:ℚ)/500000) (N 7927 120000 ((1000143:ℚ)/1000000) (N 7873 62985 ((1000159:ℚ)/1000000) E E) E) (N 8017 25002 ((200041:ℚ)/200000) (N 7963 63704 ((1000157:ℚ)/1000000) E E) E)))) (N 9661 120000 ((1000121:ℚ)/1000000) (N 8893 71144 ((1000141:ℚ)/1000000) (N 8461 26318 ((200039:ℚ)/200000) (N 8263 66104 ((125019:ℚ)/125000) (N 8191 25644 ((1000201:ℚ)/1000000) E E) (N 8431 67448 ((1000149:ℚ)/1000000) E E)) (N 8887 120000 ((100013:ℚ)/100000) (N 8863 120000 ((100013:ℚ)/100000) E E) E)) (N 9343 120000 ((250031:ℚ)/250000) (N 9241 28172 ((50009:ℚ)/50000) (N 9157 27780 ((500091:ℚ)/500000) E E) (N 9283 120000 ((8001:ℚ)/8000) E E)) (N 9613 120000 ((1000121:ℚ)/1000000) (N 9397 28574 ((1000177:ℚ)/1000000) E E) E))) (N 10687 120000 ((1000111:ℚ)/1000000) (N 10333 120000 ((500057:ℚ)/500000) (N 10111 120000 ((250029:ℚ)/250000) (N 9811 78488 ((15627:ℚ)/15625) E E) (N 10267 30306 ((250041:ℚ)/250000) E E)) (N 10657 31252 ((500079:ℚ)/500000) (N 10567 120000 ((62507:ℚ)/62500) E E) E)) (N 11071 120000 ((1000107:ℚ)/1000000) (N 11047 32261 ((1000153:ℚ)/1000000) (N 10753 120000 ((100011:ℚ)/100000) E E) E) (N 11131 120000 ((1000107:ℚ)/1000000) (N 11083 88664 ((1000113:ℚ)/1000000) E E) E))))) (N 16411 120000 ((500039:ℚ)/500000) (N 13567 120000 ((1000091:ℚ)/1000000) (N 12451 99608 ((1000101:ℚ)/1000000) (N 11593 120000 ((1000103:ℚ)/1000000) (N 11527 32789 ((250037:ℚ)/250000) (N 11383 120000 ((200021:ℚ)/200000) E E) (N 11551 120000 ((125013:ℚ)/125000) E E)) (N 12343 120000 ((500049:ℚ)/500000) (N 12007 120000 ((10001:ℚ)/10000) E E) E)) (N 12721 120000 ((31253:ℚ)/31250) (N 12553 120000 ((1000097:ℚ)/1000000) (N 12511 120000 ((1000097:ℚ)/1000000) E E) (N 12703 120000 ((31253:ℚ)/31250) E E)) (N 13183 120000 ((1000093:ℚ)/1000000) (N 13147 36366 ((250033:ℚ)/250000) E E) E))) (N 14551 38464 ((1000121:ℚ)/1000000) (N 14347 120000 ((1000087:ℚ)/1000000) (N 13921 120000 ((1000089:ℚ)/1000000) (N 13903 120000 ((1000089:ℚ)/1000000) E E) (N 14173 113384 ((1000089:ℚ)/1000000) E E)) (N 14431 120000 ((500043:ℚ)/500000) (N 14407 38464 ((500061:ℚ)/500000) E E) E)) (N 15373 120000 ((500041:ℚ)/500000) (N 15121 30242 ((7561:ℚ)/7560) (N 14821 29642 ((7411:ℚ)/7410) E E) E) (N 16381 120000 ((500039:ℚ)/500000) (N 16033 120000 ((12501:ℚ)/12500) E E) E)))) (N 22573 120000 ((1000061:ℚ)/1000000) (N 18793 120000 ((100007:ℚ)/100000) (N 18313 120000 ((125009:ℚ)/125000) (N 17467 120000 ((500037:ℚ)/500000) (N 16921 120000 ((250019:ℚ)/250000) E E) (N 17623 120000 ((500037:ℚ)/500000) E E)) (N 18523 120000 ((1000071:ℚ)/1000000) (N 18481 120000 ((1000071:ℚ)/1000000) E E) E)) (N 20743 120000 ((200013:ℚ)/200000) (N 20107 40214 ((10054:ℚ)/10053) (N 20023 120000 ((1000067:ℚ)/1000000) E E) (N 20533 120000 ((500033:ℚ)/500000) E E)) (N 22093 120000 ((500031:ℚ)/500000) (N 21313 120000 ((15626:ℚ)/15625) E E) E))) (N 27763 120000 ((1000053:ℚ)/1000000) (N 24007 120000 ((1000059:ℚ)/1000000) (N 23053 120000 ((1000061:ℚ)/1000000) (N 23011 46022 ((11506:ℚ)/11505) E E) (N 23977 120000 ((1000059:ℚ)/1000000) E E)) (N 26293 120000 ((200011:ℚ)/200000) (N 25183 120000 ((1000057:ℚ)/1000000) E E) E)) (N 29101 120000 ((250013:ℚ)/250000) (N 29023 120000 ((250013:ℚ)/250000) (N 28813 120000 ((250013:ℚ)/250000) E E) E) (N 29641 59282 ((14821:ℚ)/14820) (N 29383 120000 ((1000051:ℚ)/1000000) E E) E)))))))
set_option maxRecDepth 20000 in set_option maxHeartbeats 12000000 in
private theorem ok_wt_c4b : checkWTreeK [11,17,19] [241,967] 2 23 true true true false wt_c4b wt_c4b = true := by decide +kernel

open CaseTreeK in
private def tk_c4b : CaseTreeK :=
  (B 23 (B 29 (L 10 [1,11,17,19,23,29,121,187,209,253,289,319,323,361,391,437,493,529,551,667,841,1331,2057,2299,2783,3179]) (B 31 (L 10 [1,11,17,19,23,31,121]) (B 37 (L 10 [1,11,17,19,23,37,121]) (B 41 (L 10 [1,11,17,19,23,41,121,187,209,253,289,323,361,391,437,451,529,697,779,943,1331,1681,2057,2299,2783,3179,3553,3971,4301,4807,4913,4961,5491,5819,6137,6647,6859,7429,7667,8303,8569,8993,10051,10373,11849,12167,13243]) (B 43 (L 10 [1,11,17,19,23,43,121,187,209,253,289,323,361,391,437,473,529,731]) (B 47 (L 10 [1,11,17,19,23,47,121,187,209,253,289,323,361,391,437,517,529,799]) (B 53 (L 12 [1,11,17,19,23,53,121,187,209,253,289,323,361,391,437,529,583,901,1007,1219,1331,2057,2299,2783,2809,3179,3553,3971,4301,4807,4913,5491,5819,6137,6413,6647,6859,7429,8303,8993,9911,10051,11077,12167,13409,14641,15317,17119,19133,20723,22627,23161,25289,28037,30613,30899,34969,39083,43681,47311,47753,52877,53371,54043,60401,64009,64607,67507,70543,73117,75449,81719,83521,91333,93347,98923]) (B 59 (L 10 [1,11,17,19,23,59,121,187,209,253,289,323,361,391,437,529,649]) (B 67 (L 10 [1,11,17,19,23,67,121,187,209,253,289,323,361,391,437,529,737]) (B 71 (L 10 [1,11,17,19,23,71,121,187,209,253,289,323,361,391,437,529,781,1207,1331,1349,1633,2057,2299,2783,3179]) (B 73 (L 10 [1,11,17,19,23,73,121,187,209,253,289,323,361,391,437,529]) (B 79 (H 23 79) (B 83 (L 10 [1,11,17,19,23,83,121,187,209,253,289,323,361,391,437,529,913,1331,1411,1577,1909,2057,2299,2783,3179]) (B 89 (L 10 [1,11,17,19,23,89,121,187,209,253,289,323,361,391,437,529]) (B 97 (L 10 [1,11,17,19,23,97,121,187,209,253,289,323,361,391,437,529,1067,1331,1649,1843,2057,2231,2299,2783,3179]) (B 101 (L 10 [1,11,17,19,23,101,121,187,209,253,289,323,361,391,437,529]) (B 107 (L 10 [1,11,17,19,23,107,121,187,209,253,289,323,361,391,437,529]) (B 109 (L 10 [1,11,17,19,23,109,121,187,209,253,289,323,361,391,437,529]) (B 113 (L 10 [1,11,17,19,23,113,121,187,209,253,289,323,361,391,437,529]) (B 127 (L 10 [1,11,17,19,23,121,127,187,209,253,289,323,361,391,437,529]) (B 131 (L 10 [1,11,17,19,23,121,131,187,209,253,289,323,361,391,437,529]) (B 137 (L 10 [1,11,17,19,23,121,137,187,209,253,289,323,361,391,437,529]) (B 139 (L 10 [1,11,17,19,23,121,139,187,209,253,289,323,361,391,437,529]) (B 149 (L 10 [1,11,17,19,23,121,149,187,209,253,289,323,361,391,437,529]) (B 151 (L 10 [1,11,17,19,23,121,151,187,209,253,289,323,361,391,437,529]) (L 12 [1,11,17,19,23,121,187,209,253,289,323,361,391,437,529,1331,2057,2299,2783,3179,3553,3971,4301,4807,4913,5491,5819,6137,6647,6859,7429,8303,8993,10051,12167,14641,22627,25289,30613,34969,39083,43681,47311,52877,54043,60401,64009,67507,73117,75449,81719,83521,91333,93347,98923])))))))))))))))))))))))))) (B 29 (B 31 (L 10 [1,11,17,19,29,31,121]) (B 37 (L 10 [1,11,17,19,29,37,121]) (B 41 (L 10 [1,11,17,19,29,41,121,187,209,289,319,323,361,451,493,551,697,779,841,1189,1331,1681,2057,2299,3179,3509,3553,3971,4913,4961,5423,5491,6061,6137,6859,7667,8381,8569,9251,9367,10469,11849,13079,13243]) (B 43 (L 10 [1,11,17,19,29,43,121]) (B 47 (L 10 [1,11,17,19,29,47,121,187,209,289,319,323,361,493,517,551,799]) (B 53 (L 10 [1,11,17,19,29,53,121,187,209,289,319,323,361,493,551,583,841,901,1007,1331,1537,2057,2299,2809,3179,3509,3553,3971,4913,5423,5491,6061,6137,6413,6859,8381,9251,9367,9911,10469,11077]) (B 59 (L 10 [1,11,17,19,29,59,121,187,209,289,319,323,361,493,551,649]) (B 67 (L 10 [1,11,17,19,29,67,121,187,209,289,319,323,361,493,551,737]) (B 71 (L 10 [1,11,17,19,29,71,121,187,209,289,319,323,361,493,551,781]) (B 73 (L 10 [1,11,17,19,29,73,121,187,209,289,319,323,361,493,551]) (B 79 (H 29 79) (B 83 (L 10 [1,11,17,19,29,83,121,187,209,289,319,323,361,493,551,841,913,1331,1411,1577,2057,2299,2407,3179]) (B 89 (L 10 [1,11,17,19,29,89,121,187,209,289,319,323,361,493,551]) (B 97 (L 10 [1,11,17,19,29,97,121,187,209,289,319,323,361,493,551,841,1067,1331,1649,1843,2057,2299,2813,3179]) (B 101 (L 10 [1,11,17,19,29,101,121,187,209,289,319,323,361,493,551]) (B 107 (L 10 [1,11,17,19,29,107,121,187,209,289,319,323,361,493,551]) (B 109 (L 10 [1,11,17,19,29,109,121,187,209,289,319,323,361,493,551]) (B 113 (L 10 [1,11,17,19,29,113,121,187,209,289,319,323,361,493,551]) (B 127 (L 10 [1,11,17,19,29,121,127,187,209,289,319,323,361,493,551]) (L 12 [1,11,17,19,29,121,187,209,289,319,323,361,493,551,841,1331,2057,2299,3179,3509,3553,3971,4913,5423,5491,6061,6137,6859,8381,9251,9367,10469,14297,14641,15979,22627,24389,25289,34969,38599,39083,43681,54043,59653,60401,66671,67507,75449,83521,92191,93347])))))))))))))))))))) (B 31 (B 37 (L 10 [1,11,17,19,31,37,121]) (L 10 [1,11,17,19,31,121,187,209,289,323,341,361,527,589,961,1331,2057,2299,3179,3553,3751,3971,4913,5491,5797,6137,6479,6859,8959,10013,10571,11191])) (B 37 (B 41 (L 10 [1,11,17,19,37,41,121]) (L 10 [1,11,17,19,37,121,187,209,289,323,361,407,629,703,1331,1369,2057,2299,3179])) (B 41 (B 43 (L 10 [1,11,17,19,41,43,121]) (B 47 (L 10 [1,11,17,19,41,47,121,187,209,289,323,361,451,517,697,779,799,893,1331,1681,1927,2057,2209,2299,3179]) (B 53 (H 41 53) (B 59 (L 10 [1,11,17,19,41,59,121,187,209,289,323,361,451,649,697,779]) (B 67 (L 10 [1,11,17,19,41,67,121,187,209,289,323,361,451,697,737,779]) (B 71 (L 10 [1,11,17,19,41,71,121,187,209,289,323,361,451,697,779,781,1207,1331,1349,1681,2057,2299,2911,3179]) (B 73 (L 10 [1,11,17,19,41,73,121,187,209,289,323,361,451,697,779]) (B 79 T (B 83 (L 10 [1,11,17,19,41,83,121,187,209,289,323,361,451,697,779,913,1331,1411,1577,1681,2057,2299,3179,3403,3553,3971,4913,4961,5491,6137,6859,6889,7667,8569,10043,11849,13243]) (B 89 (L 10 [1,11,17,19,41,89,121,187,209,289,323,361,451,697,779]) (B 97 (L 10 [1,11,17,19,41,97,121,187,209,289,323,361,451,697,779,1067,1331,1649,1681,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,41,101,121,187,209,289,323,361,451,697,779]) (B 107 (L 10 [1,11,17,19,41,107,121,187,209,289,323,361,451,697,779]) (B 109 (L 10 [1,11,17,19,41,109,121,187,209,289,323,361,451,697,779]) (B 113 (L 10 [1,11,17,19,41,113,121,187,209,289,323,361,451,697,779]) (B 127 (L 10 [1,11,17,19,41,121,127,187,209,289,323,361,451,697,779]) (B 131 (L 10 [1,11,17,19,41,121,131,187,209,289,323,361,451,697,779]) (B 137 (L 10 [1,11,17,19,41,121,137,187,209,289,323,361,451,697,779]) (B 139 (L 10 [1,11,17,19,41,121,139,187,209,289,323,361,451,697,779,1331,1529,1681,2057,2299,2363,2641,3179]) (B 149 (L 10 [1,11,17,19,41,121,149,187,209,289,323,361,451,697,779]) (B 151 (L 10 [1,11,17,19,41,121,151,187,209,289,323,361,451,697,779]) (B 157 (L 10 [1,11,17,19,41,121,157,187,209,289,323,361,451,697,779,1331,1681,1727,2057,2299,2669,2983,3179]) (B 163 (L 10 [1,11,17,19,41,121,163,187,209,289,323,361,451,697,779]) (B 167 (L 10 [1,11,17,19,41,121,167,187,209,289,323,361,451,697,779]) (B 173 (L 10 [1,11,17,19,41,121,173,187,209,289,323,361,451,697,779]) (B 179 (L 10 [1,11,17,19,41,121,179,187,209,289,323,361,451,697,779]) (L 12 [1,11,17,19,41,121,187,209,289,323,361,451,697,779,1331,1681,2057,2299,3179,3553,3971,4913,4961,5491,6137,6859,7667,8569,11849,13243,14641,14801,18491,22627,25289,28577,31939,34969,39083]))))))))))))))))))))))))))) (B 43 (L 10 [1,11,17,19,43,121,187,209,289,323,361,473,731,817,1331,1849,2057,2299,3179]) (B 47 (B 53 (L 10 [1,11,17,19,47,53,121,187,209,289,323,361,517,583,799,893,901,1007,1331,2057,2209,2299,2491,2809,3179]) (B 59 (L 10 [1,11,17,19,47,59,121,187,209,289,323,361,517,649,799]) (B 67 (L 10 [1,11,17,19,47,67,121]) (B 71 (L 10 [1,11,17,19,47,71,121,187,209,289,323,361,517,781,799]) (B 73 (L 10 [1,11,17,19,47,73,121,187,209,289,323,361,517,799]) (B 79 (L 10 [1,11,17,19,47,79,121,187,209,289,323,361,517,799,869,893,1331,1343,1501,2057,2209,2299,3179,3553,3713,3971,4913,5491,5687,6137,6241,6859,8789,9559,9823,13583]) (B 83 (L 10 [1,11,17,19,47,83,121,187,209,289,323,361,517,799,893,913,1331,1411,1577,2057,2209,2299,3179]) (B 89 (L 10 [1,11,17,19,47,89,121,187,209,289,323,361,517,799]) (B 97 (L 10 [1,11,17,19,47,97,121,187,209,289,323,361,517,799]) (B 101 (L 10 [1,11,17,19,47,101,121,187,209,289,323,361,517,799]) (B 107 (L 10 [1,11,17,19,47,107,121,187,209,289,323,361,517,799]) (B 109 (L 10 [1,11,17,19,47,109,121,187,209,289,323,361,517,799]) (B 113 (L 10 [1,11,17,19,47,113,121,187,209,289,323,361,517,799]) (L 12 [1,11,17,19,47,121,187,209,289,323,361,517,799,893,1331,2057,2209,2299,3179,3553,3971,4913,5491,5687,6137,6859,8789,9823,13583,14641,15181,16967,22627,24299,25289,34969,37553,39083,41971,43681,54043,60401,62557,67507,75449,83521,93347,96679])))))))))))))) (B 53 (B 59 (L 10 [1,11,17,19,53,59,121,187,209,289,323,361,583,649,901,1003,1007,1121,1331,2057,2299,2809,3127,3179,3481]) (B 67 (L 10 [1,11,17,19,53,67,121,187,209,289,323,361,583,737]) (B 71 (L 10 [1,11,17,19,53,71,121,187,209,289,323,361,583,781,901,1007,1207,1331,1349,2057,2299,2809,3179]) (B 73 (L 10 [1,11,17,19,53,73,121,187,209,289,323,361,583]) (B 79 T (B 83 (L 10 [1,11,17,19,53,83,121,187,209,289,323,361,583,901,913,1007,1331,1411,1577,2057,2299,2809,3179,3553,3971,4399,4913,5491,6137,6413,6859,6889,9911,10043,11077]) (B 89 (L 10 [1,11,17,19,53,89,121,187,209,289,323,361,583,901,979,1007,1331,1513,1691,2057,2299,2809,3179]) (B 97 (L 10 [1,11,17,19,53,97,121,187,209,289,323,361,583,901,1007,1067,1331,1649,1843,2057,2299,2809,3179,3553,3971,4913,5141,5491,6137,6413,6859,9409,9911,11077,11737]) (B 101 (L 10 [1,11,17,19,53,101,121,187,209,289,323,361,583]) (B 107 (L 10 [1,11,17,19,53,107,121,187,209,289,323,361,583]) (B 109 (L 10 [1,11,17,19,53,109,121,187,209,289,323,361,583]) (B 113 (L 10 [1,11,17,19,53,113,121,187,209,289,323,361,583]) (B 127 (L 10 [1,11,17,19,53,121,127,187,209,289,323,361,583]) (B 131 (L 10 [1,11,17,19,53,121,131,187,209,289,323,361,583,901,1007,1331,1441,2057,2227,2299,2489,2809,3179]) (B 137 (L 10 [1,11,17,19,53,121,137,187,209,289,323,361,583,901,1007,1331,1507,2057,2299,2329,2603,2809,3179]) (B 139 (L 10 [1,11,17,19,53,121,139,187,209,289,323,361,583,901,1007,1331,1529,2057,2299,2363,2641,2809,3179]) (B 149 (L 10 [1,11,17,19,53,121,149,187,209,289,323,361,583]) (B 151 (L 10 [1,11,17,19,53,121,151,187,209,289,323,361,583]) (B 157 (L 10 [1,11,17,19,53,121,157,187,209,289,323,361,583,901,1007,1331,1727,2057,2299,2669,2809,2983,3179]) (B 163 (L 10 [1,11,17,19,53,121,163,187,209,289,323,361,583]) (B 167 (L 10 [1,11,17,19,53,121,167,187,209,289,323,361,583]) (B 173 (L 10 [1,11,17,19,53,121,173,187,209,289,323,361,583,901,1007,1331,1903,2057,2299,2809,2941,3179,3287]) (B 179 (L 10 [1,11,17,19,53,121,179,187,209,289,323,361,583]) (B 191 (L 10 [1,11,17,19,53,121,187,191,209,289,323,361,583]) (L 12 [1,11,17,19,53,121,187,209,289,323,361,583,901,1007,1331,2057,2299,2809,3179,3553,3971,4913,5491,6137,6413,6859,9911,11077,14641,15317,17119,19133,22627,25289,30899,34969,39083,43681,47753,53371,54043,60401,67507,70543,75449,83521,93347]))))))))))))))))))))))))) (B 59 (B 67 (L 10 [1,11,17,19,59,67,121]) (B 71 (L 10 [1,11,17,19,59,71,121,187,209,289,323,361,649,781]) (B 73 (L 10 [1,11,17,19,59,73,121,187,209,289,323,361,649]) (B 79 (L 10 [1,11,17,19,59,79,121,187,209,289,323,361,649,869,1003,1121,1331,1343,1501,2057,2299,3179,3481]) (B 83 (L 10 [1,11,17,19,59,83,121,187,209,289,323,361,649]) (B 89 (L 10 [1,11,17,19,59,89,121,187,209,289,323,361,649]) (B 97 (L 10 [1,11,17,19,59,97,121,187,209,289,323,361,649]) (B 101 (L 10 [1,11,17,19,59,101,121,187,209,289,323,361,649]) (B 107 (L 10 [1,11,17,19,59,107,121,187,209,289,323,361,649]) (L 10 [1,11,17,19,59,121,187,209,289,323,361,649,1003,1121,1331,2057,2299,3179,3481,3553,3971,4913,5491,6137,6859,7139,11033,12331])))))))))) (B 67 (L 10 [1,11,17,19,67,121,187,209,289,323,361,737]) (B 71 (B 73 (L 10 [1,11,17,19,71,73,121,187,209,289,323,361,781]) (B 79 (L 10 [1,11,17,19,71,79,121,187,209,289,323,361,781,869,1207,1331,1343,1349,1501,2057,2299,3179,3553,3971,4913,5041,5491,5609,6137,6241,6859,8591,9559,13277]) (B 83 (L 10 [1,11,17,19,71,83,121,187,209,289,323,361,781,913,1207,1331,1349,1411,1577,2057,2299,3179]) (B 89 (L 10 [1,11,17,19,71,89,121,187,209,289,323,361,781]) (B 97 (L 10 [1,11,17,19,71,97,121,187,209,289,323,361,781]) (B 101 (L 10 [1,11,17,19,71,101,121,187,209,289,323,361,781]) (B 107 (L 10 [1,11,17,19,71,107,121,187,209,289,323,361,781]) (B 109 (L 10 [1,11,17,19,71,109,121,187,209,289,323,361,781]) (B 113 (L 10 [1,11,17,19,71,113,121,187,209,289,323,361,781]) (B 127 (L 10 [1,11,17,19,71,121,127]) (L 10 [1,11,17,19,71,121,187,209,289,323,361,781,1207,1331,1349,2057,2299,3179,3553,3971,4913,5041,5491,6137,6859,8591,13277]))))))))))) (B 73 (B 79 (L 10 [1,11,17,19,73,79,121,187,209,289,323,361,803,869,1241,1331,1343,1387,1501,2057,2299,3179]) (B 83 (L 10 [1,11,17,19,73,83,121,187,209,289,323,361]) (B 89 (L 10 [1,11,17,19,73,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,73,97,121,187,209,289,323,361]) (L 10 [1,11,17,19,73,121,187,209,289,323,361,803,1241,1331,1387,2057,2299,3179,3553,3971,4913,5329,5491,6137,6859,8833,13651]))))) (B 79 (B 83 (H 79 83) (B 89 (L 10 [1,11,17,19,79,89,121,187,209,289,323,361,869,979,1331,1343,1501,1513,1691,2057,2299,3179]) (B 97 (H 79 97) (B 101 (L 10 [1,11,17,19,79,101,121,187,209,289,323,361,869,1111,1331,1343,1501,1717,1919,2057,2299,3179]) (B 107 (L 10 [1,11,17,19,79,107,121,187,209,289,323,361,869,1177,1331,1343,1501,1819,2033,2057,2299,3179]) (B 109 (L 10 [1,11,17,19,79,109,121,187,209,289,323,361,869,1199,1331,1343,1501,1853,2057,2071,2299,3179]) (B 113 (L 10 [1,11,17,19,79,113,121,187,209,289,323,361,869,1243,1331,1343,1501,1921,2057,2147,2299,3179]) (B 127 (L 10 [1,11,17,19,79,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,79,121,131,187,209,289,323,361,869,1331,1343,1441,1501,2057,2227,2299,2489,3179]) (B 137 (L 10 [1,11,17,19,79,121,137,187,209,289,323,361,869,1331,1343,1501,1507,2057,2299,2329,2603,3179,3553,3971,4913,5491,6137,6241,6859,9559,10823]) (B 139 (L 12 [1,11,17,19,79,121,139,187,209,289,323,361,869,1331,1343,1501,1529,2057,2299,2363,2641,3179,3553,3971,4913,5491,6137,6241,6859,9559,10981,14641,14773,16511,16819,19321,22627,22831,25289,25517,25993,28519,29051,34969,39083]) (B 149 (L 10 [1,11,17,19,79,121,149,187,209,289,323,361,869,1331,1343,1501,1639,2057,2299,2533,2831,3179]) (B 151 (L 10 [1,11,17,19,79,121,151,187,209,289,323,361]) (B 157 (L 10 [1,11,17,19,79,121,157,187,209,289,323,361]) (B 163 (L 10 [1,11,17,19,79,121,163,187,209,289,323,361,869,1331,1343,1501,1793,2057,2299,2771,3097,3179]) (B 167 (L 10 [1,11,17,19,79,121,167,187,209,289,323,361,869,1331,1343,1501,1837,2057,2299,2839,3173,3179]) (B 173 (L 10 [1,11,17,19,79,121,173,187,209,289,323,361,869,1331,1343,1501,1903,2057,2299,2941,3179,3287,3553,3971,4913,5491,6137,6241,6859,9559,13667]) (B 179 (L 10 [1,11,17,19,79,121,179,187,209,289,323,361,869,1331,1343,1501,1969,2057,2299,3043,3179,3401]) (B 191 (L 10 [1,11,17,19,79,121,187,191,209,289,323,361,869,1331,1343,1501,2057,2101,2299,3179,3247]) (B 193 (L 10 [1,11,17,19,79,121,187,193,209,289,323,361,869,1331,1343,1501,2057,2123,2299,3179,3281]) (B 197 (L 10 [1,11,17,19,79,121,187,197,209,289,323,361,869,1331,1343,1501,2057,2167,2299,3179,3349]) (B 199 (L 10 [1,11,17,19,79,121,187,199,209,289,323,361,869,1331,1343,1501,2057,2189,2299,3179,3383,3553,3781,3971,4913,5491,6137,6241,6859,9559]) (B 211 (L 10 [1,11,17,19,79,121,187,209,211,289,323,361,869,1331,1343,1501,2057,2299,2321,3179,3553,3587,3971,4009,4913,5491,6137,6241,6859,9559]) (B 223 (L 10 [1,11,17,19,79,121,187,209,223,289,323,361,869,1331,1343,1501,2057,2299,2453,3179]) (B 227 (L 10 [1,11,17,19,79,121,187,209,227,289,323,361,869,1331,1343,1501,2057,2299,2497,3179]) (B 229 (L 10 [1,11,17,19,79,121,187,209,229,289,323,361,869,1331,1343,1501,2057,2299,2519,3179,3553,3893,3971,4351,4913,5491,6137,6241,6859,9559]) (B 233 (L 10 [1,11,17,19,79,121,187,209,233,289,323,361,869,1331,1343,1501,2057,2299,2563,3179]) (B 239 (L 10 [1,11,17,19,79,121,187,209,239,289,323,361,869,1331,1343,1501,2057,2299,2629,3179]) (B 241 (L 10 [1,11,17,19,79,121,187,209,241,289,323,361,869,1331,1343,1501,2057,2299,2651,3179]) (B 251 (L 10 [1,11,17,19,79,121,187,209,251,289,323,361,869,1331,1343,1501,2057,2299,2761,3179]) (B 257 (L 10 [1,11,17,19,79,121,187,209,257,289,323,361,869,1331,1343,1501,2057,2299,2827,3179]) (B 263 (L 10 [1,11,17,19,79,121,187,209,263,289,323,361,869,1331,1343,1501,2057,2299,2893,3179]) (B 269 (L 10 [1,11,17,19,79,121,187,209,269,289,323,361,869,1331,1343,1501,2057,2299,2959,3179]) (B 271 (L 10 [1,11,17,19,79,121,187,209,271,289,323,361]) (B 277 (L 10 [1,11,17,19,79,121,187,209,277,289,323,361,869,1331,1343,1501,2057,2299,3047,3179]) (B 281 (L 10 [1,11,17,19,79,121,187,209,281,289,323,361,869,1331,1343,1501,2057,2299,3091,3179]) (B 283 (L 10 [1,11,17,19,79,121,187,209,283,289,323,361,869,1331,1343,1501,2057,2299,3113,3179]) (B 293 (L 10 [1,11,17,19,79,121,187,209,289,293,323,361,869,1331,1343,1501,2057,2299,3179,3223]) (B 307 (L 10 [1,11,17,19,79,121,187,209,289,307,323,361,869,1331,1343,1501,2057,2299,3179,3377,3553,3971,4913,5219,5491,5833,6137,6241,6859,9559]) (B 311 (L 10 [1,11,17,19,79,121,187,209,289,311,323,361,869,1331,1343,1501,2057,2299,3179,3421]) (L 12 [1,11,17,19,79,121,187,209,289,323,361,869,1331,1343,1501,2057,2299,3179,3553,3971,4913,5491,6137,6241,6859,9559,14641,14773,16511,22627,22831,25289,25517,28519,34969,39083,43681,54043,60401,67507,68651,75449,83521,93347]))))))))))))))))))))))))))))))))))))))))) (B 83 (B 89 (L 10 [1,11,17,19,83,89,121,187,209,289,323,361]) (B 97 (L 10 [1,11,17,19,83,97,121,187,209,289,323,361,913,1067,1331,1411,1577,1649,1843,2057,2299,3179]) (B 101 (L 10 [1,11,17,19,83,101,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,83,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,83,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,83,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,83,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,83,121,131,187,209,289,323,361]) (B 137 (L 10 [1,11,17,19,83,121,137,187,209,289,323,361]) (B 139 (L 10 [1,11,17,19,83,121,139,187,209,289,323,361,913,1331,1411,1529,1577,2057,2299,2363,2641,3179]) (B 149 (L 10 [1,11,17,19,83,121,149,187,209,289,323,361]) (L 10 [1,11,17,19,83,121,187,209,289,323,361,913,1331,1411,1577,2057,2299,3179,3553,3971,4913,5491,6137,6859,6889,10043])))))))))))) (B 89 (B 97 (L 10 [1,11,17,19,89,97,121,187,209,289,323,361]) (L 12 [1,11,17,19,89,121,187,209,289,323,361,979,1331,1513,1691,2057,2299,3179,3553,3971,4913,5491,6137,6859,7921,10769,14641,16643,18601,22627,25289,25721,28747,32129,34969,39083])) (B 97 (B 101 (L 10 [1,11,17,19,97,101,121,187,209,289,323,361]) (B 107 (L 10 [1,11,17,19,97,107,121,187,209,289,323,361]) (B 109 (L 10 [1,11,17,19,97,109,121,187,209,289,323,361]) (B 113 (L 10 [1,11,17,19,97,113,121,187,209,289,323,361]) (B 127 (L 10 [1,11,17,19,97,121,127]) (B 131 (L 10 [1,11,17,19,97,121,131,187,209,289,323,361]) (B 137 (L 10 [1,11,17,19,97,121,137,187,209,289,323,361]) (L 12 [1,11,17,19,97,121,187,209,289,323,361,1067,1331,1649,1843,2057,2299,3179,3553,3971,4913,5491,6137,6859,9409,11737,14641,18139,20273,22627,25289,28033,31331,34969,35017,39083])))))))) (B 101 (L 10 [1,11,17,19,101,121,187,209,289,323,361,1111,1331,1717,1919,2057,2299,3179,3553,3971,4913,5491,6137,6859,10201,12221]) (B 107 (L 10 [1,11,17,19,107,121,187,209,289,323,361,1177,1331,1819,2033,2057,2299,3179]) (B 109 (L 10 [1,11,17,19,109,121,187,209,289,323,361,1199,1331,1853,2057,2071,2299,3179]) (B 113 (L 10 [1,11,17,19,113,121,187,209,289,323,361,1243,1331,1921,2057,2147,2299,3179]) (B 127 (L 10 [1,11,17,19,121,127,187,209,289,323,361]) (B 131 (L 10 [1,11,17,19,121,131,187,209,289,323,361,1331,1441,2057,2227,2299,2489,3179]) (B 137 (L 10 [1,11,17,19,121,137,187,209,289,323,361,1331,1507,2057,2299,2329,2603,3179]) (B 139 (L 10 [1,11,17,19,121,139,187,209,289,323,361,1331,1529,2057,2299,2363,2641,3179]) (B 149 (L 10 [1,11,17,19,121,149,187,209,289,323,361]) (B 151 (L 10 [1,11,17,19,121,151,187,209,289,323,361]) (B 157 (L 10 [1,11,17,19,121,157,187,209,289,323,361,1331,1727,2057,2299,2669,2983,3179]) (B 163 (L 10 [1,11,17,19,121,163,187,209,289,323,361]) (B 167 (L 10 [1,11,17,19,121,167,187,209,289,323,361]) (B 173 (L 10 [1,11,17,19,121,173,187,209,289,323,361]) (B 179 (L 10 [1,11,17,19,121,179,187,209,289,323,361]) (L 12 [1,11,17,19,121,187,209,289,323,361,1331,2057,2299,3179,3553,3971,4913,5491,6137,6859,14641,22627,25289,34969,39083]))))))))))))))))))))))))))))))))
set_option maxRecDepth 30000 in set_option maxHeartbeats 24000000 in
private theorem ok_tk_c4b : checkTreeK true true [11,17,19] [241,967] true true true false wt_c4b.lookup [241,967] [13,61,103,181] false false false true false false [11,17,19] 23 tk_c4b = true := by decide +kernel


open WTree in
private def w_e5_29_79_hi : WTree :=
  (N 13903 528314 ((5000379:ℚ)/5000000) (N 2203 29720 ((10005213:ℚ)/10000000) (N 373 24157 ((250691:ℚ)/250000) (N 73 16463 ((5069109:ℚ)/5000000) (N 37 147 ((162691:ℚ)/156250) (N 13 7 ((70766479:ℚ)/65000000) (N 7 7 ((10109497:ℚ)/8125000) E E) (N 31 110 ((525703:ℚ)/500000) E E)) (N 61 945 ((2037099:ℚ)/2000000) (N 43 6575 ((1279459:ℚ)/1250000) E E) (N 67 4163 ((10154133:ℚ)/10000000) E E))) (N 157 550 ((2525121:ℚ)/2500000) (N 127 27703 ((2519867:ℚ)/2500000) (N 103 1630 ((10109497:ℚ)/10000000) E E) (N 151 6344 ((10069401:ℚ)/10000000) E E)) (N 271 960 ((2011573:ℚ)/2000000) (N 241 11957 ((5021587:ℚ)/5000000) E E) (N 313 4358 ((2509139:ℚ)/2500000) E E)))) (N 967 3744 ((2503923:ℚ)/2500000) (N 577 2281 ((10026123:ℚ)/10000000) (N 487 29588 ((2505303:ℚ)/2500000) (N 463 98525 ((5010901:ℚ)/5000000) E E) (N 541 8343 ((10020887:ℚ)/10000000) E E)) (N 631 44348 ((100163:ℚ)/100000) (N 607 2351 ((5012503:ℚ)/5000000) E E) (N 823 143887 ((1001229:ℚ)/1000000) E E))) (N 1291 84036 ((2001597:ℚ)/2000000) (N 1153 196081 ((1251097:ℚ)/1250000) (N 1087 295664 ((2502317:ℚ)/2500000) E E) (N 1213 73532 ((10008517:ℚ)/10000000) E E)) (N 2143 142860 ((10004807:ℚ)/10000000) (N 1933 116962 ((2001069:ℚ)/2000000) E E) E)))) (N 5503 374204 ((10001871:ℚ)/10000000) (N 4327 232561 ((5001199:ℚ)/5000000) (N 2887 140848 ((5001803:ℚ)/5000000) (N 2503 33560 ((625287:ℚ)/625000) (N 2311 5234 ((1251019:ℚ)/1250000) E E) (N 2551 9811 ((250149:ℚ)/250000) E E)) (N 3343 176994 ((2000621:ℚ)/2000000) (N 3001 44447 ((10003783:ℚ)/10000000) E E) (N 3943 56983 ((1250361:ℚ)/1250000) E E))) (N 4987 19289 ((10003043:ℚ)/10000000) (N 4621 12065 ((10003823:ℚ)/10000000) (N 4597 600000 ((10002209:ℚ)/10000000) E E) (N 4831 18470 ((5001577:ℚ)/5000000) E E)) (N 5167 19963 ((5001469:ℚ)/5000000) (N 5101 256413 ((10002039:ℚ)/10000000) E E) (N 5323 234212 ((2000393:ℚ)/2000000) E E)))) (N 9661 425084 ((10001083:ℚ)/10000000) (N 8467 600000 ((2000243:ℚ)/2000000) (N 6277 23840 ((10002433:ℚ)/10000000) (N 5737 600000 ((10001777:ℚ)/10000000) E E) (N 8191 31058 ((2000373:ℚ)/2000000) E E)) (N 9241 34785 ((5000829:ℚ)/5000000) (N 9157 34485 ((10001673:ℚ)/10000000) E E) (N 9343 600000 ((625069:ℚ)/625000) E E))) (N 11551 438938 ((625057:ℚ)/625000) (N 10111 444884 ((5000517:ℚ)/5000000) (N 9973 600000 ((10001037:ℚ)/10000000) E E) (N 10333 600000 ((5000501:ℚ)/5000000) E E)) (N 12553 477014 ((10000839:ℚ)/10000000) (N 12007 600000 ((10000867:ℚ)/10000000) E E) E))))) (N 78607 600000 ((10000161:ℚ)/10000000) (N 31957 105266 ((10000503:ℚ)/10000000) (N 18481 591392 ((400023:ℚ)/400000) (N 16381 600000 ((2500161:ℚ)/2500000) (N 14731 471392 ((5000361:ℚ)/5000000) (N 14173 163937 ((2500207:ℚ)/2500000) E E) (N 15583 600000 ((2500169:ℚ)/2500000) E E)) (N 17623 190479 ((10000673:ℚ)/10000000) (N 16411 600000 ((10000643:ℚ)/10000000) E E) (N 18313 600000 ((500029:ℚ)/500000) E E))) (N 24007 600000 ((200009:ℚ)/200000) (N 21487 600000 ((10000499:ℚ)/10000000) (N 20023 208336 ((2500149:ℚ)/2500000) E E) (N 23977 600000 ((10000451:ℚ)/10000000) E E)) (N 27763 600000 ((5000197:ℚ)/5000000) (N 24547 600000 ((10000441:ℚ)/10000000) E E) (N 31543 600000 ((10000351:ℚ)/10000000) E E)))) (N 57037 165292 ((10000297:ℚ)/10000000) (N 48487 145988 ((1250043:ℚ)/1250000) (N 37003 600000 ((625019:ℚ)/625000) (N 32911 263288 ((500019:ℚ)/500000) E E) (N 46093 368744 ((625017:ℚ)/625000) E E)) (N 49927 600000 ((5000117:ℚ)/5000000) (N 49057 600000 ((5000119:ℚ)/5000000) E E) (N 53503 428024 ((5000117:ℚ)/5000000) E E))) (N 73453 587624 ((10000171:ℚ)/10000000) (N 63103 600000 ((156253:ℚ)/156250) (N 59263 600000 ((10000203:ℚ)/10000000) E E) (N 63913 600000 ((1000019:ℚ)/1000000) E E)) (N 77893 600000 ((5000081:ℚ)/5000000) (N 76471 202023 ((1000023:ℚ)/1000000) E E) E)))) (N 163327 600000 ((2000019:ℚ)/2000000) (N 114073 600000 ((10000121:ℚ)/10000000) (N 95467 600000 ((10000139:ℚ)/10000000) (N 92383 600000 ((5000071:ℚ)/5000000) (N 86767 600000 ((10000149:ℚ)/10000000) E E) (N 94291 600000 ((500007:ℚ)/500000) E E)) (N 107647 600000 ((10000127:ℚ)/10000000) (N 96973 600000 ((10000137:ℚ)/10000000) E E) (N 113383 600000 ((5000061:ℚ)/5000000) E E))) (N 140983 600000 ((2000021:ℚ)/2000000) (N 127033 600000 ((10000113:ℚ)/10000000) (N 117127 600000 ((10000119:ℚ)/10000000) E E) (N 131071 600000 ((1000011:ℚ)/1000000) E E)) (N 152941 600000 ((10000099:ℚ)/10000000) (N 147583 600000 ((5000051:ℚ)/5000000) E E) (N 160183 600000 ((312503:ℚ)/312500) E E)))) (N 237157 600000 ((2500019:ℚ)/2500000) (N 208657 600000 ((5000041:ℚ)/5000000) (N 190387 600000 ((5000043:ℚ)/5000000) (N 184831 369662 ((92416:ℚ)/92415) E E) (N 193951 600000 ((2000017:ℚ)/2000000) E E)) (N 228751 600000 ((5000039:ℚ)/5000000) (N 224443 600000 ((5000039:ℚ)/5000000) E E) (N 234211 468422 ((117106:ℚ)/117105) E E))) (N 279751 600000 ((1000007:ℚ)/1000000) (N 263287 526574 ((131644:ℚ)/131643) (N 241603 600000 ((400003:ℚ)/400000) E E) (N 266683 600000 ((10000071:ℚ)/10000000) E E)) (N 299743 600000 ((149872:ℚ)/149871) (N 295663 600000 ((147832:ℚ)/147831) E E) E))))))
private def em_e5_29_79_hi : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(29,14),(79,12),(121,12),(187,10),(209,10),(289,10),(319,10),(323,10),(361,10),(493,10),(551,10),(841,8),(869,8),(1331,8),(1343,8),(1501,8),(2057,8),(2291,8),(2299,8),(3179,6),(3509,6),(3553,6),(3971,6),(4913,6),(5423,6),(5491,6),(6061,6),(6137,6),(6241,6),(6859,6),(8381,6),(9251,6),(9367,6),(9559,4),(10469,4),(14297,4),(14641,4),(14773,4),(15979,4),(16511,4),(22627,4),(22831,4),(24389,4),(25201,4),(25289,4),(25517,4),(28519,4),(34969,4),(38599,2),(38947,2),(39083,2),(43529,2),(43681,2),(54043,2),(59653,2),(60401,2),(66439,2),(66671,2),(67507,2),(68651,2),(75449,2),(83521,2),(92191,2),(93347,2),(101761,2),(103037,2),(104329,2),(105149,2),(106097,2),(115159,2),(116603,2),(118579,2),(130321,2),(142477,2),(157267,0),(159239,0),(161051,0),(162503,0),(175769,0),(177973,0),(180989,0),(181621,0),(198911,0),(243049,0),(248897,0),(251141,0),(268279,0),(271643,0),(277211,0),(278179,0),(280687,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_29_79_hi : checkWTreeK [11,17,19,29,79] [] 0 1000 true true false false w_e5_29_79_hi w_e5_29_79_hi = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_29_79_hi : checkLeaf5 [11,17,19,29,79] [] true true false false w_e5_29_79_hi.lookup [] false true true false true true [11,17,19,29,79] em_e5_29_79_hi = true := by decide +kernel

open WTree in
private def w_e5_29_79_no373 : WTree :=
  (N 10111 400000 ((125013:ℚ)/125000) (N 2203 29030 ((10005229:ℚ)/10000000) (N 271 959 ((5028941:ℚ)/5000000) (N 67 4148 ((203083:ℚ)/200000) (N 37 147 ((10412243:ℚ)/10000000) (N 13 7 ((70766591:ℚ)/65000000) (N 7 7 ((10109513:ℚ)/8125000) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 6541 ((10235689:ℚ)/10000000) E E) E)) (N 127 27437 ((403179:ℚ)/400000) (N 103 1628 ((10109513:ℚ)/10000000) (N 73 16236 ((2534559:ℚ)/2500000) E E) E) (N 157 549 ((10100501:ℚ)/10000000) (N 151 6338 ((2517351:ℚ)/2500000) E E) E))) (N 823 129035 ((5006153:ℚ)/5000000) (N 577 2277 ((10026139:ℚ)/10000000) (N 463 91327 ((5010909:ℚ)/5000000) (N 313 4342 ((10036573:ℚ)/10000000) E E) (N 541 8284 ((1252613:ℚ)/1250000) E E)) (N 631 42738 ((10016317:ℚ)/10000000) (N 607 2351 ((5012503:ℚ)/5000000) E E) E)) (N 1213 73532 ((10008517:ℚ)/10000000) (N 1153 169494 ((1251099:ℚ)/1250000) (N 1087 295664 ((2502317:ℚ)/2500000) E E) E) (N 2143 127391 ((1250603:ℚ)/1250000) (N 1291 78743 ((10008001:ℚ)/10000000) E E) E)))) (N 5101 224444 ((200041:ℚ)/200000) (N 3943 54350 ((2000581:ℚ)/2000000) (N 2887 125789 ((10003623:ℚ)/10000000) (N 2503 32629 ((10004609:ℚ)/10000000) (N 2311 5211 ((10008169:ℚ)/10000000) E E) (N 2551 9759 ((10005971:ℚ)/10000000) E E)) (N 3343 155041 ((10003121:ℚ)/10000000) (N 3001 42829 ((50019:ℚ)/50000) E E) E)) (N 4621 11943 ((15631:ℚ)/15625) (N 4597 400000 ((5001113:ℚ)/5000000) (N 4327 194177 ((2000483:ℚ)/2000000) E E) E) (N 4987 18996 ((10003059:ℚ)/10000000) (N 4831 18419 ((10003157:ℚ)/10000000) E E) E))) (N 8191 30260 ((5000941:ℚ)/5000000) (N 5503 374204 ((10001871:ℚ)/10000000) (N 5323 234212 ((2000393:ℚ)/2000000) (N 5167 19649 ((5001477:ℚ)/5000000) E E) E) (N 6277 23615 ((10002441:ℚ)/10000000) (N 5737 400000 ((5000897:ℚ)/5000000) E E) E)) (N 9343 400000 ((10001121:ℚ)/10000000) (N 9241 33786 ((400067:ℚ)/400000) (N 8467 400000 ((625077:ℚ)/625000) E E) E) (N 9973 400000 ((10001053:ℚ)/10000000) (N 9661 400000 ((5000543:ℚ)/5000000) E E) E))))) (N 57037 144930 ((5000157:ℚ)/5000000) (N 24007 400000 ((10000467:ℚ)/10000000) (N 16381 400000 ((10000661:ℚ)/10000000) (N 12553 400000 ((10000847:ℚ)/10000000) (N 11551 400000 ((2500229:ℚ)/2500000) (N 10333 400000 ((5000509:ℚ)/5000000) E E) (N 12007 400000 ((10000883:ℚ)/10000000) E E)) (N 14731 400000 ((10000729:ℚ)/10000000) (N 13903 400000 ((1000077:ℚ)/1000000) E E) E)) (N 20023 176994 ((10000613:ℚ)/10000000) (N 18481 400000 ((625037:ℚ)/625000) (N 17623 165292 ((10000689:ℚ)/10000000) E E) E) (N 23977 400000 ((2500117:ℚ)/2500000) (N 21487 400000 ((2500129:ℚ)/2500000) E E) E))) (N 37003 400000 ((10000321:ℚ)/10000000) (N 31543 400000 ((625023:ℚ)/625000) (N 27763 400000 ((10000411:ℚ)/10000000) (N 24547 400000 ((5000229:ℚ)/5000000) E E) E) (N 32911 263288 ((500019:ℚ)/500000) (N 31957 96621 ((250013:ℚ)/250000) E E) E)) (N 49057 400000 ((5000127:ℚ)/5000000) (N 48487 129873 ((10000361:ℚ)/10000000) (N 46093 368744 ((625017:ℚ)/625000) E E) E) (N 53503 400000 ((10000237:ℚ)/10000000) (N 49927 400000 ((10000251:ℚ)/10000000) E E) E)))) (N 114073 400000 ((5000069:ℚ)/5000000) (N 86767 400000 ((5000083:ℚ)/5000000) (N 76471 172416 ((10000247:ℚ)/10000000) (N 63103 400000 ((10000209:ℚ)/10000000) (N 59263 400000 ((10000219:ℚ)/10000000) E E) (N 63913 400000 ((10000207:ℚ)/10000000) E E)) (N 78607 400000 ((5000089:ℚ)/5000000) (N 77893 400000 ((10000179:ℚ)/10000000) E E) E)) (N 95467 400000 ((2000031:ℚ)/2000000) (N 94291 400000 ((10000157:ℚ)/10000000) (N 92383 400000 ((10000159:ℚ)/10000000) E E) E) (N 107647 400000 ((10000143:ℚ)/10000000) (N 96973 400000 ((5000077:ℚ)/5000000) E E) E))) (N 152941 400000 ((2500029:ℚ)/2500000) (N 131071 400000 ((10000127:ℚ)/10000000) (N 127033 400000 ((10000129:ℚ)/10000000) (N 117127 400000 ((1250017:ℚ)/1250000) E E) E) (N 147583 400000 ((5000059:ℚ)/5000000) (N 140983 400000 ((10000121:ℚ)/10000000) E E) E)) (N 184831 369662 ((92416:ℚ)/92415) (N 163327 400000 ((625007:ℚ)/625000) (N 160183 400000 ((10000113:ℚ)/10000000) E E) E) (N 193951 400000 ((5000051:ℚ)/5000000) (N 190387 400000 ((10000103:ℚ)/10000000) E E) E))))))
private def em_e5_29_79_no373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(29,12),(79,12),(121,10),(187,10),(209,10),(289,10),(319,10),(323,10),(361,10),(493,8),(551,8),(841,8),(869,8),(1331,8),(1343,8),(1501,8),(2057,6),(2291,6),(2299,6),(3179,6),(3509,6),(3553,6),(3971,6),(4913,6),(5423,6),(5491,6),(6061,6),(6137,6),(6241,6),(6859,4),(8381,4),(9251,4),(9367,4),(9559,4),(10469,4),(14297,4),(14641,4),(14773,4),(15979,4),(16511,4),(22627,4),(22831,4),(24389,4),(25201,2),(25289,2),(25517,2),(28519,2),(34969,2),(38599,2),(38947,2),(39083,2),(43529,2),(43681,2),(54043,2),(59653,2),(60401,2),(66439,2),(66671,2),(67507,2),(68651,2),(75449,2),(83521,2),(92191,2),(93347,2),(101761,0),(103037,0),(104329,0),(105149,0),(106097,0),(115159,0),(116603,0),(118579,0),(130321,0),(142477,0),(157267,0),(159239,0),(161051,0),(162503,0),(175769,0),(177973,0),(180989,0),(181621,0),(198911,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_29_79_no373 : checkWTreeK [11,17,19,29,79] [241,373,967] 0 1000 true true true false w_e5_29_79_no373 w_e5_29_79_no373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_29_79_no373 : checkLeaf5 [11,17,19,29,79] [241,373,967] true true true false w_e5_29_79_no373.lookup [241,967] false false true false true true [11,17,19,29,79] em_e5_29_79_no373 = true := by decide +kernel

open WTree in
private def w_e5_29_79_in373 : WTree :=
  (N 8467 400000 ((625077:ℚ)/625000) (N 823 129035 ((5006153:ℚ)/5000000) (N 151 6338 ((2517351:ℚ)/2500000) (N 61 7 ((62:ℚ)/61) (N 31 124 ((2622951:ℚ)/2500000) (N 13 7 ((70766591:ℚ)/65000000) (N 7 7 ((10109513:ℚ)/8125000) E E) E) (N 43 6541 ((10235689:ℚ)/10000000) (N 37 147 ((10412243:ℚ)/10000000) E E) E)) (N 103 1628 ((10109513:ℚ)/10000000) (N 73 16236 ((2534559:ℚ)/2500000) (N 67 4181 ((79329:ℚ)/78125) E E) E) (N 127 27437 ((403179:ℚ)/400000) E E))) (N 463 91327 ((5010909:ℚ)/5000000) (N 313 4342 ((10036573:ℚ)/10000000) (N 271 962 ((10057829:ℚ)/10000000) (N 157 549 ((10100501:ℚ)/10000000) E E) E) (N 373 23671 ((10027657:ℚ)/10000000) E E)) (N 607 2351 ((5012503:ℚ)/5000000) (N 577 2277 ((10026139:ℚ)/10000000) (N 541 8470 ((10020851:ℚ)/10000000) E E) E) (N 631 42738 ((10016317:ℚ)/10000000) E E)))) (N 3943 54350 ((2000581:ℚ)/2000000) (N 2203 29030 ((10005229:ℚ)/10000000) (N 1213 73532 ((10008517:ℚ)/10000000) (N 1153 169494 ((1251099:ℚ)/1250000) (N 1087 295664 ((2502317:ℚ)/2500000) E E) E) (N 2143 168070 ((5002393:ℚ)/5000000) (N 1291 78743 ((10008001:ℚ)/10000000) E E) E)) (N 2887 125789 ((10003623:ℚ)/10000000) (N 2503 32629 ((10004609:ℚ)/10000000) (N 2311 5211 ((10008169:ℚ)/10000000) E E) E) (N 3001 42829 ((50019:ℚ)/50000) E E))) (N 5167 19649 ((5001477:ℚ)/5000000) (N 4831 18419 ((10003157:ℚ)/10000000) (N 4621 11943 ((15631:ℚ)/15625) (N 4327 400000 ((5001181:ℚ)/5000000) E E) E) (N 4987 18996 ((10003059:ℚ)/10000000) E E)) (N 6277 23615 ((10002441:ℚ)/10000000) (N 5737 400000 ((5000897:ℚ)/5000000) (N 5503 374204 ((10001871:ℚ)/10000000) E E) E) (N 8191 30260 ((5000941:ℚ)/5000000) E E))))) (N 31957 96621 ((250013:ℚ)/250000) (N 14731 400000 ((10000729:ℚ)/10000000) (N 10333 400000 ((5000509:ℚ)/5000000) (N 9661 400000 ((5000543:ℚ)/5000000) (N 9343 400000 ((10001121:ℚ)/10000000) (N 9241 33786 ((400067:ℚ)/400000) E E) E) (N 10111 400000 ((125013:ℚ)/125000) (N 9973 400000 ((10001053:ℚ)/10000000) E E) E)) (N 12553 400000 ((10000847:ℚ)/10000000) (N 12007 400000 ((10000883:ℚ)/10000000) (N 11551 400000 ((2500229:ℚ)/2500000) E E) E) (N 14173 143887 ((2000169:ℚ)/2000000) E E))) (N 21487 400000 ((2500129:ℚ)/2500000) (N 18481 400000 ((625037:ℚ)/625000) (N 17623 165292 ((10000689:ℚ)/10000000) (N 16381 400000 ((10000661:ℚ)/10000000) E E) E) (N 20023 176994 ((10000613:ℚ)/10000000) E E)) (N 24547 400000 ((5000229:ℚ)/5000000) (N 24007 400000 ((10000467:ℚ)/10000000) (N 23977 400000 ((2500117:ℚ)/2500000) E E) E) (N 31543 400000 ((625023:ℚ)/625000) E E)))) (N 95467 400000 ((2000031:ℚ)/2000000) (N 63103 400000 ((10000209:ℚ)/10000000) (N 49927 400000 ((10000251:ℚ)/10000000) (N 49057 400000 ((5000127:ℚ)/5000000) (N 46093 368744 ((625017:ℚ)/625000) E E) E) (N 59263 400000 ((10000219:ℚ)/10000000) (N 57037 144930 ((5000157:ℚ)/5000000) E E) E)) (N 78607 400000 ((5000089:ℚ)/5000000) (N 77893 400000 ((10000179:ℚ)/10000000) (N 63913 400000 ((10000207:ℚ)/10000000) E E) E) (N 92383 400000 ((10000159:ℚ)/10000000) E E))) (N 140983 400000 ((10000121:ℚ)/10000000) (N 114073 400000 ((5000069:ℚ)/5000000) (N 113383 400000 ((10000139:ℚ)/10000000) (N 107647 400000 ((10000143:ℚ)/10000000) E E) E) (N 131071 400000 ((10000127:ℚ)/10000000) E E)) (N 160183 400000 ((10000113:ℚ)/10000000) (N 147583 400000 ((5000059:ℚ)/5000000) (N 145723 400000 ((10000119:ℚ)/10000000) E E) E) (N 184831 369662 ((92416:ℚ)/92415) E E))))))
private def em_e5_29_79_in373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(29,12),(79,12),(121,10),(187,10),(209,10),(289,10),(319,10),(323,10),(361,10),(493,8),(551,8),(841,8),(869,8),(1331,8),(1343,8),(1501,8),(2057,6),(2291,6),(2299,6),(3179,6),(3509,6),(3553,6),(3971,6),(4913,6),(5423,6),(5491,6),(6061,6),(6137,6),(6241,6),(6859,4),(8381,4),(9251,4),(9367,4),(9559,4),(10469,4),(14297,4),(14641,4),(14773,4),(15979,4),(16511,4),(22627,4),(22831,4),(24389,4),(25201,2),(25289,2),(25517,2),(28519,2),(34969,2),(38599,2),(38947,2),(39083,2),(43529,2),(43681,2),(54043,2),(59653,2),(60401,2),(66439,2),(66671,2),(67507,2),(68651,2),(75449,2),(83521,2),(92191,2),(93347,2),(101761,0),(103037,0),(104329,0),(105149,0),(106097,0),(115159,0),(116603,0),(118579,0),(130321,0),(142477,0),(157267,0),(159239,0),(161051,0),(162503,0),(175769,0),(177973,0),(180989,0),(181621,0),(198911,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_29_79_in373 : checkWTreeK [11,17,19,29,79] [241,967] 0 1000 true true true true w_e5_29_79_in373 w_e5_29_79_in373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_29_79_in373 : checkLeaf5 [11,17,19,29,79] [241,967] true true true true w_e5_29_79_in373.lookup [241,967] false false true false true true [11,17,19,29,79] em_e5_29_79_in373 = true := by decide +kernel

open WTree in
private def w_e5_41_53_hi : WTree :=
  (N 17137 61352 ((1000091:ℚ)/1000000) (N 3361 178574 ((625193:ℚ)/625000) (N 487 29588 ((2505303:ℚ)/2500000) (N 103 1635 ((10109461:ℚ)/10000000) (N 43 8223 ((1279381:ℚ)/1250000) (N 31 110 ((525703:ℚ)/500000) (N 13 7 ((70766227:ℚ)/65000000) (N 7 7 ((10109461:ℚ)/8125000) E E) E) (N 37 147 ((10412109:ℚ)/10000000) E E)) (N 67 4163 ((10154133:ℚ)/10000000) (N 61 945 ((2037099:ℚ)/2000000) E E) (N 73 18118 ((5069053:ℚ)/5000000) E E))) (N 241 11957 ((5021587:ℚ)/5000000) (N 163 2498 ((5034707:ℚ)/5000000) (N 151 6344 ((10069401:ℚ)/10000000) (N 127 55558 ((10079103:ℚ)/10000000) E E) E) (N 211 825 ((5035919:ℚ)/5000000) E E)) (N 373 24157 ((250691:ℚ)/250000) (N 271 960 ((2011573:ℚ)/2000000) E E) (N 421 34846 ((10024329:ℚ)/10000000) E E)))) (N 1291 84036 ((2001597:ℚ)/2000000) (N 967 3744 ((2503923:ℚ)/2500000) (N 607 2351 ((5012503:ℚ)/5000000) (N 577 2281 ((10026123:ℚ)/10000000) (N 541 8343 ((10020887:ℚ)/10000000) E E) E) (N 823 194177 ((5006127:ℚ)/5000000) E E)) (N 1153 196081 ((1251097:ℚ)/1250000) (N 1087 295664 ((2502317:ℚ)/2500000) E E) (N 1213 73532 ((10008517:ℚ)/10000000) E E))) (N 2143 142860 ((10004807:ℚ)/10000000) (N 1801 18590 ((1000663:ℚ)/1000000) (N 1303 58826 ((2001603:ℚ)/2000000) E E) (N 1933 116962 ((2001069:ℚ)/2000000) E E)) (N 2887 140848 ((5001803:ℚ)/5000000) (N 2311 5234 ((1251019:ℚ)/1250000) E E) (N 3343 176994 ((2000621:ℚ)/2000000) E E))))) (N 8191 31058 ((2000373:ℚ)/2000000) (N 5167 19963 ((5001469:ℚ)/5000000) (N 4597 600000 ((10002209:ℚ)/10000000) (N 4027 15676 ((125047:ℚ)/125000) (N 3607 13729 ((1000423:ℚ)/1000000) (N 3391 12766 ((10004517:ℚ)/10000000) E E) E) (N 4327 232561 ((5001199:ℚ)/5000000) E E)) (N 4663 205172 ((10002243:ℚ)/10000000) (N 4621 12065 ((10003823:ℚ)/10000000) E E) (N 4831 18470 ((5001577:ℚ)/5000000) E E))) (N 6781 216992 ((10001567:ℚ)/10000000) (N 5737 600000 ((10001777:ℚ)/10000000) (N 5503 374204 ((10001871:ℚ)/10000000) (N 5323 234212 ((2000393:ℚ)/2000000) E E) E) (N 6277 23840 ((10002433:ℚ)/10000000) E E)) (N 7213 285717 ((10001457:ℚ)/10000000) (N 7207 600000 ((10001421:ℚ)/10000000) E E) (N 8053 600000 ((2500319:ℚ)/2500000) E E)))) (N 13567 600000 ((10000771:ℚ)/10000000) (N 10333 600000 ((5000501:ℚ)/5000000) (N 9343 600000 ((625069:ℚ)/625000) (N 9241 34785 ((5000829:ℚ)/5000000) (N 9157 34485 ((10001673:ℚ)/10000000) E E) E) (N 9661 425084 ((10001083:ℚ)/10000000) E E)) (N 11971 600000 ((10000869:ℚ)/10000000) (N 11551 438938 ((625057:ℚ)/625000) E E) (N 12553 477014 ((10000839:ℚ)/10000000) E E))) (N 15583 600000 ((2500169:ℚ)/2500000) (N 14407 52496 ((2500269:ℚ)/2500000) (N 14173 163937 ((2500207:ℚ)/2500000) E E) (N 14431 600000 ((10000727:ℚ)/10000000) E E)) (N 16381 600000 ((2500161:ℚ)/2500000) (N 16111 600000 ((2000131:ℚ)/2000000) E E) (N 16411 600000 ((10000643:ℚ)/10000000) E E)))))) (N 114661 259743 ((2000033:ℚ)/2000000) (N 49057 600000 ((5000119:ℚ)/5000000) (N 28627 600000 ((10000383:ℚ)/10000000) (N 19843 600000 ((5000269:ℚ)/5000000) (N 18481 591392 ((400023:ℚ)/400000) (N 18313 600000 ((500029:ℚ)/500000) (N 17383 600000 ((10000609:ℚ)/10000000) E E) E) (N 18523 600000 ((5000287:ℚ)/5000000) E E)) (N 22303 600000 ((5000241:ℚ)/5000000) (N 22153 222225 ((5000271:ℚ)/5000000) E E) (N 24547 600000 ((10000441:ℚ)/10000000) E E))) (N 39877 600000 ((2000057:ℚ)/2000000) (N 34273 600000 ((5000163:ℚ)/5000000) (N 32911 263288 ((500019:ℚ)/500000) (N 28813 600000 ((10000381:ℚ)/10000000) E E) E) (N 34543 285717 ((250009:ℚ)/250000) E E)) (N 46093 368744 ((625017:ℚ)/625000) (N 41983 600000 ((625017:ℚ)/625000) E E) (N 47497 143887 ((200007:ℚ)/200000) E E)))) (N 92383 600000 ((5000071:ℚ)/5000000) (N 57727 600000 ((10000207:ℚ)/10000000) (N 53791 115609 ((10000359:ℚ)/10000000) (N 53593 600000 ((500011:ℚ)/500000) (N 53503 428024 ((5000117:ℚ)/5000000) E E) E) (N 57331 121215 ((500017:ℚ)/500000) E E)) (N 74623 596984 ((1250021:ℚ)/1250000) (N 73453 587624 ((10000171:ℚ)/10000000) E E) (N 78607 600000 ((10000161:ℚ)/10000000) E E))) (N 105943 600000 ((78126:ℚ)/78125) (N 94993 600000 ((10000139:ℚ)/10000000) (N 94291 600000 ((500007:ℚ)/500000) E E) (N 102607 240966 ((10000181:ℚ)/10000000) E E)) (N 109141 600000 ((80001:ℚ)/80000) (N 107581 250002 ((10000173:ℚ)/10000000) E E) (N 113383 600000 ((5000061:ℚ)/5000000) E E))))) (N 215161 600000 ((125001:ℚ)/125000) (N 168673 600000 ((10000093:ℚ)/10000000) (N 131071 600000 ((1000011:ℚ)/1000000) (N 127033 600000 ((10000113:ℚ)/10000000) (N 117127 600000 ((10000119:ℚ)/10000000) (N 115327 259743 ((2500041:ℚ)/2500000) E E) E) (N 127717 600000 ((625007:ℚ)/625000) E E)) (N 144847 600000 ((10000103:ℚ)/10000000) (N 136951 285717 ((625009:ℚ)/625000) E E) (N 147583 600000 ((5000051:ℚ)/5000000) E E))) (N 190387 600000 ((5000043:ℚ)/5000000) (N 184831 369662 ((92416:ℚ)/92415) (N 177223 600000 ((1000009:ℚ)/1000000) E E) (N 189583 600000 ((10000087:ℚ)/10000000) E E)) (N 205213 600000 ((10000083:ℚ)/10000000) (N 205171 410342 ((102586:ℚ)/102585) E E) (N 208657 600000 ((5000041:ℚ)/5000000) E E)))) (N 260677 600000 ((1250009:ℚ)/1250000) (N 241603 600000 ((400003:ℚ)/400000) (N 230653 600000 ((10000077:ℚ)/10000000) (N 229321 600000 ((10000077:ℚ)/10000000) (N 216991 433982 ((108496:ℚ)/108495) E E) E) (N 234211 468422 ((117106:ℚ)/117105) E E)) (N 255511 600000 ((10000073:ℚ)/10000000) (N 245071 600000 ((400003:ℚ)/400000) E E) (N 257791 600000 ((10000073:ℚ)/10000000) E E))) (N 276343 600000 ((1000007:ℚ)/1000000) (N 273901 600000 ((1000007:ℚ)/1000000) (N 263287 526574 ((131644:ℚ)/131643) E E) (N 274093 600000 ((1000007:ℚ)/1000000) E E)) (N 279751 600000 ((1000007:ℚ)/1000000) (N 278143 600000 ((1000007:ℚ)/1000000) E E) (N 295663 600000 ((147832:ℚ)/147831) E E)))))))
private def em_e5_41_53_hi : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(41,12),(53,12),(121,12),(187,10),(209,10),(289,10),(323,10),(361,10),(451,10),(583,10),(697,8),(779,8),(901,8),(1007,8),(1331,8),(1681,8),(2057,8),(2173,8),(2299,8),(2809,6),(3179,6),(3553,6),(3971,6),(4913,6),(4961,6),(5491,6),(6137,6),(6413,6),(6859,6),(7667,6),(8569,6),(9911,4),(11077,4),(11849,4),(13243,4),(14641,4),(14801,4),(15317,4),(17119,4),(18491,4),(19133,4),(22627,4),(23903,4),(25289,4),(28577,4),(30899,4),(31939,4),(34969,4),(36941,4),(39083,2),(41287,2),(43681,2),(47753,2),(53371,2),(54043,2),(54571,2),(60401,2),(67507,2),(68921,2),(70543,2),(75449,2),(83521,2),(84337,2),(89093,2),(93347,2),(94259,2),(104329,2),(109021,2),(115169,2),(116603,2),(121847,2),(130321,2),(130339,2),(145673,2),(148877,2),(161051,0),(162811,0),(168487,0),(188309,0),(201433,0),(203401,0),(210463,0),(225131,0),(248897,0),(251617,0),(260389,0),(262933,0),(278179,0),(281219,0),(291023,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_41_53_hi : checkWTreeK [11,17,19,41,53] [] 0 1000 true true false false w_e5_41_53_hi w_e5_41_53_hi = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_41_53_hi : checkLeaf5 [11,17,19,41,53] [] true true false false w_e5_41_53_hi.lookup [] false true true false true false [11,17,19,41,53] em_e5_41_53_hi = true := by decide +kernel

open WTree in
private def w_e5_41_53_no373 : WTree :=
  (N 11971 400000 ((5000443:ℚ)/5000000) (N 2311 5211 ((10008169:ℚ)/10000000) (N 271 959 ((5028941:ℚ)/5000000) (N 67 4148 ((203083:ℚ)/200000) (N 37 147 ((10412127:ℚ)/10000000) (N 13 7 ((35383173:ℚ)/32500000) (N 7 7 ((5054739:ℚ)/4062500) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 8196 ((639691:ℚ)/625000) E E) E)) (N 151 6338 ((2517351:ℚ)/2500000) (N 103 1632 ((5054739:ℚ)/5000000) (N 73 17844 ((10138123:ℚ)/10000000) E E) (N 127 54498 ((10079111:ℚ)/10000000) E E)) (N 211 824 ((5035927:ℚ)/5000000) (N 163 2495 ((10069423:ℚ)/10000000) E E) E))) (N 1153 169494 ((1251099:ℚ)/1250000) (N 607 2351 ((5012503:ℚ)/5000000) (N 541 8284 ((1252613:ℚ)/1250000) (N 421 33901 ((2004869:ℚ)/2000000) E E) (N 577 2277 ((10026139:ℚ)/10000000) E E)) (N 1087 295664 ((2502317:ℚ)/2500000) (N 823 166669 ((10012271:ℚ)/10000000) E E) E)) (N 1303 57333 ((1251003:ℚ)/1250000) (N 1291 78743 ((10008001:ℚ)/10000000) (N 1213 73532 ((10008517:ℚ)/10000000) E E) E) (N 2143 127391 ((1250603:ℚ)/1250000) (N 1801 18301 ((10006647:ℚ)/10000000) E E) E)))) (N 5503 374204 ((10001871:ℚ)/10000000) (N 4327 194177 ((2000483:ℚ)/2000000) (N 3391 12766 ((10004517:ℚ)/10000000) (N 3343 155041 ((10003121:ℚ)/10000000) (N 2887 125789 ((10003623:ℚ)/10000000) E E) (N 3361 155041 ((2000621:ℚ)/2000000) E E)) (N 4027 15482 ((156309:ℚ)/156250) (N 3607 13701 ((10004233:ℚ)/10000000) E E) E)) (N 4831 18419 ((10003157:ℚ)/10000000) (N 4621 11943 ((15631:ℚ)/15625) (N 4597 400000 ((5001113:ℚ)/5000000) E E) (N 4663 205172 ((10002243:ℚ)/10000000) E E)) (N 5323 234212 ((2000393:ℚ)/2000000) (N 5167 19649 ((5001477:ℚ)/5000000) E E) E))) (N 8191 30260 ((5000941:ℚ)/5000000) (N 7207 400000 ((5000719:ℚ)/5000000) (N 6277 23615 ((10002441:ℚ)/10000000) (N 5737 400000 ((5000897:ℚ)/5000000) E E) (N 6781 216992 ((10001567:ℚ)/10000000) E E)) (N 8053 400000 ((2500323:ℚ)/2500000) (N 7213 274094 ((500073:ℚ)/500000) E E) E)) (N 9661 400000 ((5000543:ℚ)/5000000) (N 9343 400000 ((10001121:ℚ)/10000000) (N 9241 33786 ((400067:ℚ)/400000) E E) E) (N 11551 400000 ((2500229:ℚ)/2500000) (N 10333 400000 ((5000509:ℚ)/5000000) E E) E))))) (N 53791 107582 ((26896:ℚ)/26895) (N 24547 400000 ((5000229:ℚ)/5000000) (N 17137 58482 ((5000463:ℚ)/5000000) (N 14431 400000 ((10000743:ℚ)/10000000) (N 13567 400000 ((2500197:ℚ)/2500000) (N 12553 400000 ((10000847:ℚ)/10000000) E E) (N 14407 50254 ((10001093:ℚ)/10000000) E E)) (N 16381 400000 ((10000661:ℚ)/10000000) (N 16111 400000 ((10000671:ℚ)/10000000) E E) E)) (N 19843 400000 ((5000277:ℚ)/5000000) (N 18481 400000 ((625037:ℚ)/625000) (N 17383 400000 ((5000313:ℚ)/5000000) E E) (N 18523 400000 ((1000059:ℚ)/1000000) E E)) (N 22303 400000 ((10000499:ℚ)/10000000) (N 22153 186918 ((10000559:ℚ)/10000000) E E) E))) (N 41983 400000 ((10000289:ℚ)/10000000) (N 34273 400000 ((5000171:ℚ)/5000000) (N 28813 400000 ((5000199:ℚ)/5000000) (N 28627 400000 ((25001:ℚ)/25000) E E) (N 32911 263288 ((500019:ℚ)/500000) E E)) (N 39877 400000 ((10000301:ℚ)/10000000) (N 34543 276344 ((5000181:ℚ)/5000000) E E) E)) (N 49057 400000 ((5000127:ℚ)/5000000) (N 47497 128208 ((10000367:ℚ)/10000000) (N 46093 368744 ((625017:ℚ)/625000) E E) E) (N 53593 400000 ((10000237:ℚ)/10000000) (N 53503 400000 ((10000237:ℚ)/10000000) E E) E)))) (N 115327 230654 ((57664:ℚ)/57663) (N 94993 400000 ((2500039:ℚ)/2500000) (N 78607 400000 ((5000089:ℚ)/5000000) (N 57727 400000 ((312507:ℚ)/312500) (N 57331 114663 ((28666:ℚ)/28665) E E) (N 74623 400000 ((2000037:ℚ)/2000000) E E)) (N 94291 400000 ((10000157:ℚ)/10000000) (N 92383 400000 ((10000159:ℚ)/10000000) E E) E)) (N 107581 215162 ((53791:ℚ)/53790) (N 105943 400000 ((2000029:ℚ)/2000000) (N 102607 205214 ((51304:ℚ)/51303) E E) E) (N 114661 229323 ((57331:ℚ)/57330) (N 109141 400000 ((5000071:ℚ)/5000000) E E) E))) (N 147583 400000 ((5000059:ℚ)/5000000) (N 131071 400000 ((10000127:ℚ)/10000000) (N 127033 400000 ((10000129:ℚ)/10000000) (N 117127 400000 ((1250017:ℚ)/1250000) E E) (N 127717 400000 ((10000129:ℚ)/10000000) E E)) (N 144847 400000 ((250003:ℚ)/250000) (N 136951 273902 ((68476:ℚ)/68475) E E) E)) (N 184831 369662 ((92416:ℚ)/92415) (N 177223 400000 ((10000107:ℚ)/10000000) (N 168673 400000 ((1000011:ℚ)/1000000) E E) E) (N 190387 400000 ((10000103:ℚ)/10000000) (N 189583 400000 ((10000103:ℚ)/10000000) E E) E))))))
private def em_e5_41_53_no373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(41,12),(53,12),(121,10),(187,10),(209,10),(289,10),(323,10),(361,10),(451,8),(583,8),(697,8),(779,8),(901,8),(1007,8),(1331,8),(1681,6),(2057,6),(2173,6),(2299,6),(2809,6),(3179,6),(3553,6),(3971,6),(4913,6),(4961,6),(5491,6),(6137,6),(6413,4),(6859,4),(7667,4),(8569,4),(9911,4),(11077,4),(11849,4),(13243,4),(14641,4),(14801,4),(15317,4),(17119,4),(18491,4),(19133,4),(22627,4),(23903,4),(25289,2),(28577,2),(30899,2),(31939,2),(34969,2),(36941,2),(39083,2),(41287,2),(43681,2),(47753,2),(53371,2),(54043,2),(54571,2),(60401,2),(67507,2),(68921,2),(70543,2),(75449,2),(83521,2),(84337,2),(89093,2),(93347,2),(94259,2),(104329,0),(109021,0),(115169,0),(116603,0),(121847,0),(130321,0),(130339,0),(145673,0),(148877,0),(161051,0),(162811,0),(168487,0),(188309,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_41_53_no373 : checkWTreeK [11,17,19,41,53] [241,373,967] 0 1000 true true true false w_e5_41_53_no373 w_e5_41_53_no373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_41_53_no373 : checkLeaf5 [11,17,19,41,53] [241,373,967] true true true false w_e5_41_53_no373.lookup [241,967] false false true false true false [11,17,19,41,53] em_e5_41_53_no373 = true := by decide +kernel

open WTree in
private def w_e5_41_53_in373 : WTree :=
  (N 8053 400000 ((2500323:ℚ)/2500000) (N 1087 295664 ((2502317:ℚ)/2500000) (N 151 6338 ((2517351:ℚ)/2500000) (N 61 7 ((62:ℚ)/61) (N 31 124 ((2622951:ℚ)/2500000) (N 13 7 ((70765849:ℚ)/65000000) (N 7 7 ((10109407:ℚ)/8125000) E E) E) (N 43 8196 ((639691:ℚ)/625000) (N 37 147 ((10412127:ℚ)/10000000) E E) E)) (N 103 1642 ((10109407:ℚ)/10000000) (N 73 17844 ((10138123:ℚ)/10000000) (N 67 4181 ((79329:ℚ)/78125) E E) E) (N 127 55251 ((5039553:ℚ)/5000000) E E))) (N 421 50002 ((5012077:ℚ)/5000000) (N 271 962 ((10057829:ℚ)/10000000) (N 211 831 ((5035831:ℚ)/5000000) (N 163 2572 ((10069183:ℚ)/10000000) E E) E) (N 373 23671 ((10027657:ℚ)/10000000) E E)) (N 607 2351 ((5012503:ℚ)/5000000) (N 577 2277 ((10026139:ℚ)/10000000) (N 541 8470 ((10020851:ℚ)/10000000) E E) E) (N 823 400000 ((10012201:ℚ)/10000000) E E)))) (N 4027 15482 ((156309:ℚ)/156250) (N 2143 168070 ((5002393:ℚ)/5000000) (N 1291 78743 ((10008001:ℚ)/10000000) (N 1213 73532 ((10008517:ℚ)/10000000) (N 1153 169494 ((1251099:ℚ)/1250000) E E) E) (N 1801 18301 ((10006647:ℚ)/10000000) (N 1303 181821 ((2001557:ℚ)/2000000) E E) E)) (N 3361 155041 ((2000621:ℚ)/2000000) (N 2887 125789 ((10003623:ℚ)/10000000) (N 2311 5211 ((10008169:ℚ)/10000000) E E) E) (N 3391 12766 ((10004517:ℚ)/10000000) E E))) (N 5503 374204 ((10001871:ℚ)/10000000) (N 4831 18419 ((10003157:ℚ)/10000000) (N 4621 11943 ((15631:ℚ)/15625) (N 4327 400000 ((5001181:ℚ)/5000000) E E) E) (N 5167 19649 ((5001477:ℚ)/5000000) E E)) (N 6781 216992 ((10001567:ℚ)/10000000) (N 6277 23615 ((10002441:ℚ)/10000000) (N 5737 400000 ((5000897:ℚ)/5000000) E E) E) (N 7207 400000 ((5000719:ℚ)/5000000) E E))))) (N 39877 400000 ((10000301:ℚ)/10000000) (N 14407 50254 ((10001093:ℚ)/10000000) (N 11551 400000 ((2500229:ℚ)/2500000) (N 9343 400000 ((10001121:ℚ)/10000000) (N 9241 33786 ((400067:ℚ)/400000) (N 8191 30260 ((5000941:ℚ)/5000000) E E) E) (N 10333 400000 ((5000509:ℚ)/5000000) (N 9661 400000 ((5000543:ℚ)/5000000) E E) E)) (N 13567 400000 ((2500197:ℚ)/2500000) (N 12553 400000 ((10000847:ℚ)/10000000) (N 11971 400000 ((5000443:ℚ)/5000000) E E) E) (N 14173 143887 ((2000169:ℚ)/2000000) E E))) (N 22303 400000 ((10000499:ℚ)/10000000) (N 17383 400000 ((5000313:ℚ)/5000000) (N 16381 400000 ((10000661:ℚ)/10000000) (N 16111 400000 ((10000671:ℚ)/10000000) E E) E) (N 18481 400000 ((625037:ℚ)/625000) E E)) (N 28813 400000 ((5000199:ℚ)/5000000) (N 28627 400000 ((25001:ℚ)/25000) (N 24547 400000 ((5000229:ℚ)/5000000) E E) E) (N 34543 276344 ((5000181:ℚ)/5000000) E E)))) (N 113383 400000 ((10000139:ℚ)/10000000) (N 53791 107582 ((26896:ℚ)/26895) (N 49057 400000 ((5000127:ℚ)/5000000) (N 46093 368744 ((625017:ℚ)/625000) (N 41983 400000 ((10000289:ℚ)/10000000) E E) E) (N 53593 400000 ((10000237:ℚ)/10000000) E E)) (N 105943 400000 ((2000029:ℚ)/2000000) (N 92383 400000 ((10000159:ℚ)/10000000) (N 78607 400000 ((5000089:ℚ)/5000000) E E) E) (N 107581 215162 ((53791:ℚ)/53790) E E))) (N 145723 400000 ((10000119:ℚ)/10000000) (N 131071 400000 ((10000127:ℚ)/10000000) (N 127717 400000 ((10000129:ℚ)/10000000) (N 115327 230654 ((57664:ℚ)/57663) E E) E) (N 136951 273902 ((68476:ℚ)/68475) E E)) (N 184831 369662 ((92416:ℚ)/92415) (N 166783 400000 ((1000011:ℚ)/1000000) (N 147583 400000 ((5000059:ℚ)/5000000) E E) E) (N 189583 400000 ((10000103:ℚ)/10000000) E E))))))
private def em_e5_41_53_in373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(41,12),(53,12),(121,10),(187,10),(209,10),(289,10),(323,10),(361,10),(451,8),(583,8),(697,8),(779,8),(901,8),(1007,8),(1331,8),(1681,6),(2057,6),(2173,6),(2299,6),(2809,6),(3179,6),(3553,6),(3971,6),(4913,6),(4961,6),(5491,6),(6137,6),(6413,4),(6859,4),(7667,4),(8569,4),(9911,4),(11077,4),(11849,4),(13243,4),(14641,4),(14801,4),(15317,4),(17119,4),(18491,4),(19133,4),(22627,4),(23903,4),(25289,2),(28577,2),(30899,2),(31939,2),(34969,2),(36941,2),(39083,2),(41287,2),(43681,2),(47753,2),(53371,2),(54043,2),(54571,2),(60401,2),(67507,2),(68921,2),(70543,2),(75449,2),(83521,2),(84337,2),(89093,2),(93347,2),(94259,2),(104329,0),(109021,0),(115169,0),(116603,0),(121847,0),(130321,0),(130339,0),(145673,0),(148877,0),(161051,0),(162811,0),(168487,0),(188309,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_41_53_in373 : checkWTreeK [11,17,19,41,53] [241,967] 0 1000 true true true true w_e5_41_53_in373 w_e5_41_53_in373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_41_53_in373 : checkLeaf5 [11,17,19,41,53] [241,967] true true true true w_e5_41_53_in373.lookup [241,967] false false true false true false [11,17,19,41,53] em_e5_41_53_in373 = true := by decide +kernel

open WTree in
private def w_e5_79_97_hi : WTree :=
  (N 12007 600000 ((10000867:ℚ)/10000000) (N 1291 84036 ((2001597:ℚ)/2000000) (N 241 11957 ((5021587:ℚ)/5000000) (N 67 4163 ((10154133:ℚ)/10000000) (N 37 147 ((10412109:ℚ)/10000000) (N 13 7 ((70766227:ℚ)/65000000) (N 7 7 ((10109461:ℚ)/8125000) E E) (N 31 110 ((525703:ℚ)/500000) E E)) (N 61 945 ((2037099:ℚ)/2000000) (N 43 8223 ((1279381:ℚ)/1250000) E E) E)) (N 151 6344 ((10069401:ℚ)/10000000) (N 103 1635 ((10109461:ℚ)/10000000) (N 73 18118 ((5069053:ℚ)/5000000) E E) (N 127 55558 ((10079103:ℚ)/10000000) E E)) (N 193 2733 ((5029589:ℚ)/5000000) (N 157 550 ((2525121:ℚ)/2500000) E E) E))) (N 607 2351 ((5012503:ℚ)/5000000) (N 487 29588 ((2505303:ℚ)/2500000) (N 313 4358 ((2509139:ℚ)/2500000) (N 271 960 ((2011573:ℚ)/2000000) E E) (N 373 24157 ((250691:ℚ)/250000) E E)) (N 577 2281 ((10026123:ℚ)/10000000) (N 541 8343 ((10020887:ℚ)/10000000) E E) E)) (N 1087 295664 ((2502317:ℚ)/2500000) (N 823 194177 ((5006127:ℚ)/5000000) (N 631 44348 ((100163:ℚ)/100000) E E) (N 967 3744 ((2503923:ℚ)/2500000) E E)) (N 1213 73532 ((10008517:ℚ)/10000000) (N 1153 196081 ((1251097:ℚ)/1250000) E E) E)))) (N 5323 234212 ((2000393:ℚ)/2000000) (N 3001 44447 ((10003783:ℚ)/10000000) (N 2311 5234 ((1251019:ℚ)/1250000) (N 1933 116962 ((2001069:ℚ)/2000000) (N 1543 23699 ((5003663:ℚ)/5000000) E E) (N 2143 142860 ((10004807:ℚ)/10000000) E E)) (N 2887 140848 ((5001803:ℚ)/5000000) (N 2503 33560 ((625287:ℚ)/625000) E E) E)) (N 4621 12065 ((10003823:ℚ)/10000000) (N 4327 232561 ((5001199:ℚ)/5000000) (N 3343 176994 ((2000621:ℚ)/2000000) E E) (N 4597 600000 ((10002209:ℚ)/10000000) E E)) (N 5167 19963 ((5001469:ℚ)/5000000) (N 4831 18470 ((5001577:ℚ)/5000000) E E) E))) (N 9241 34785 ((5000829:ℚ)/5000000) (N 6793 600000 ((5000753:ℚ)/5000000) (N 5737 600000 ((10001777:ℚ)/10000000) (N 5503 374204 ((10001871:ℚ)/10000000) E E) (N 6277 23840 ((10002433:ℚ)/10000000) E E)) (N 9157 34485 ((10001673:ℚ)/10000000) (N 8191 31058 ((2000373:ℚ)/2000000) E E) E)) (N 10111 444884 ((5000517:ℚ)/5000000) (N 9661 425084 ((10001083:ℚ)/10000000) (N 9343 600000 ((625069:ℚ)/625000) E E) E) (N 11551 438938 ((625057:ℚ)/625000) (N 10333 600000 ((5000501:ℚ)/5000000) E E) E))))) (N 53593 600000 ((500011:ℚ)/500000) (N 24007 600000 ((200009:ℚ)/200000) (N 16411 600000 ((10000643:ℚ)/10000000) (N 14173 163937 ((2500207:ℚ)/2500000) (N 12553 477014 ((10000839:ℚ)/10000000) (N 12343 600000 ((2500211:ℚ)/2500000) E E) (N 13903 528314 ((5000379:ℚ)/5000000) E E)) (N 16381 600000 ((2500161:ℚ)/2500000) (N 15583 600000 ((2500169:ℚ)/2500000) E E) E)) (N 21487 600000 ((10000499:ℚ)/10000000) (N 18481 591392 ((400023:ℚ)/400000) (N 18313 600000 ((500029:ℚ)/500000) E E) (N 20023 208336 ((2500149:ℚ)/2500000) E E)) (N 23977 600000 ((10000451:ℚ)/10000000) (N 23473 600000 ((500023:ℚ)/500000) E E) E))) (N 46093 368744 ((625017:ℚ)/625000) (N 34543 285717 ((250009:ℚ)/250000) (N 27763 600000 ((5000197:ℚ)/5000000) (N 24547 600000 ((10000441:ℚ)/10000000) E E) (N 32911 263288 ((500019:ℚ)/500000) E E)) (N 39877 600000 ((2000057:ℚ)/2000000) (N 36277 600000 ((10000309:ℚ)/10000000) E E) E)) (N 49663 397304 ((2500063:ℚ)/2500000) (N 49057 600000 ((5000119:ℚ)/5000000) (N 47497 143887 ((200007:ℚ)/200000) E E) E) (N 53503 428024 ((5000117:ℚ)/5000000) (N 49927 600000 ((5000117:ℚ)/5000000) E E) E)))) (N 147583 600000 ((5000051:ℚ)/5000000) (N 94993 600000 ((10000139:ℚ)/10000000) (N 78607 600000 ((10000161:ℚ)/10000000) (N 73453 587624 ((10000171:ℚ)/10000000) (N 57037 165292 ((10000297:ℚ)/10000000) E E) (N 76471 202023 ((1000023:ℚ)/1000000) E E)) (N 94291 600000 ((500007:ℚ)/500000) (N 92383 600000 ((5000071:ℚ)/5000000) E E) E)) (N 127033 600000 ((10000113:ℚ)/10000000) (N 114073 600000 ((10000121:ℚ)/10000000) (N 113383 600000 ((5000061:ℚ)/5000000) E E) (N 117127 600000 ((10000119:ℚ)/10000000) E E)) (N 144847 600000 ((10000103:ℚ)/10000000) (N 131071 600000 ((1000011:ℚ)/1000000) E E) E))) (N 237157 600000 ((2500019:ℚ)/2500000) (N 190387 600000 ((5000043:ℚ)/5000000) (N 160183 600000 ((312503:ℚ)/312500) (N 152941 600000 ((10000099:ℚ)/10000000) E E) (N 184831 369662 ((92416:ℚ)/92415) E E)) (N 234211 468422 ((117106:ℚ)/117105) (N 208657 600000 ((5000041:ℚ)/5000000) E E) E)) (N 276343 600000 ((1000007:ℚ)/1000000) (N 263287 526574 ((131644:ℚ)/131643) (N 241603 600000 ((400003:ℚ)/400000) E E) E) (N 295663 600000 ((147832:ℚ)/147831) (N 279751 600000 ((1000007:ℚ)/1000000) E E) E))))))
private def em_e5_79_97_hi : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(79,12),(97,12),(121,12),(187,10),(209,10),(289,10),(323,10),(361,10),(869,8),(1067,8),(1331,8),(1343,8),(1501,8),(1649,8),(1843,8),(2057,8),(2299,8),(3179,6),(3553,6),(3971,6),(4913,6),(5491,6),(6137,6),(6241,6),(6859,6),(7663,6),(9409,4),(9559,4),(11737,4),(14641,4),(14773,4),(16511,4),(18139,4),(20273,4),(22627,4),(22831,4),(25289,4),(25517,4),(28033,4),(28519,4),(31331,4),(34969,4),(35017,4),(39083,2),(43681,2),(54043,2),(60401,2),(67507,2),(68651,2),(75449,2),(83521,2),(84293,2),(93347,2),(103499,2),(104329,2),(105149,2),(106097,2),(116603,2),(118579,2),(129107,2),(130271,2),(130321,2),(145597,2),(159953,0),(161051,0),(162503,0),(178771,0),(181621,0),(199529,0),(223003,0),(248897,0),(251141,0),(278179,0),(280687,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_97_hi : checkWTreeK [11,17,19,79,97] [] 0 1000 true true false false w_e5_79_97_hi w_e5_79_97_hi = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_97_hi : checkLeaf5 [11,17,19,79,97] [] true true false false w_e5_79_97_hi.lookup [] false true true false true true [11,17,19,79,97] em_e5_79_97_hi = true := by decide +kernel

open WTree in
private def w_e5_79_97_no373 : WTree :=
  (N 9661 400000 ((5000543:ℚ)/5000000) (N 1213 73532 ((10008517:ℚ)/10000000) (N 157 549 ((10100501:ℚ)/10000000) (N 61 7 ((62:ℚ)/61) (N 31 124 ((2622951:ℚ)/2500000) (N 13 7 ((35383173:ℚ)/32500000) (N 7 7 ((5054739:ℚ)/4062500) E E) E) (N 43 8196 ((639691:ℚ)/625000) (N 37 147 ((10412127:ℚ)/10000000) E E) E)) (N 103 1632 ((5054739:ℚ)/5000000) (N 73 17844 ((10138123:ℚ)/10000000) (N 67 4148 ((203083:ℚ)/200000) E E) E) (N 151 6338 ((2517351:ℚ)/2500000) (N 127 54498 ((10079111:ℚ)/10000000) E E) E))) (N 607 2351 ((5012503:ℚ)/5000000) (N 313 4342 ((10036573:ℚ)/10000000) (N 271 959 ((5028941:ℚ)/5000000) (N 193 2726 ((2011839:ℚ)/2000000) E E) E) (N 577 2277 ((10026139:ℚ)/10000000) (N 541 8284 ((1252613:ℚ)/1250000) E E) E)) (N 1087 295664 ((2502317:ℚ)/2500000) (N 823 166669 ((10012271:ℚ)/10000000) (N 631 42738 ((10016317:ℚ)/10000000) E E) E) (N 1153 169494 ((1251099:ℚ)/1250000) E E)))) (N 4621 11943 ((15631:ℚ)/15625) (N 2887 125789 ((10003623:ℚ)/10000000) (N 2143 127391 ((1250603:ℚ)/1250000) (N 1543 23231 ((10007343:ℚ)/10000000) (N 1291 78743 ((10008001:ℚ)/10000000) E E) E) (N 2503 32629 ((10004609:ℚ)/10000000) (N 2311 5211 ((10008169:ℚ)/10000000) E E) E)) (N 4327 194177 ((2000483:ℚ)/2000000) (N 3343 155041 ((10003121:ℚ)/10000000) (N 3001 42829 ((50019:ℚ)/50000) E E) E) (N 4597 400000 ((5001113:ℚ)/5000000) E E))) (N 6277 23615 ((10002441:ℚ)/10000000) (N 5323 234212 ((2000393:ℚ)/2000000) (N 5167 19649 ((5001477:ℚ)/5000000) (N 4831 18419 ((10003157:ℚ)/10000000) E E) E) (N 5737 400000 ((5000897:ℚ)/5000000) (N 5503 374204 ((10001871:ℚ)/10000000) E E) E)) (N 9241 33786 ((400067:ℚ)/400000) (N 8191 30260 ((5000941:ℚ)/5000000) (N 6793 400000 ((10001523:ℚ)/10000000) E E) E) (N 9343 400000 ((10001121:ℚ)/10000000) E E))))) (N 47497 128208 ((10000367:ℚ)/10000000) (N 21487 400000 ((2500129:ℚ)/2500000) (N 12553 400000 ((10000847:ℚ)/10000000) (N 11551 400000 ((2500229:ℚ)/2500000) (N 10333 400000 ((5000509:ℚ)/5000000) (N 10111 400000 ((125013:ℚ)/125000) E E) E) (N 12343 400000 ((10000861:ℚ)/10000000) (N 12007 400000 ((10000883:ℚ)/10000000) E E) E)) (N 18481 400000 ((625037:ℚ)/625000) (N 16381 400000 ((10000661:ℚ)/10000000) (N 13903 400000 ((1000077:ℚ)/1000000) E E) E) (N 20023 176994 ((10000613:ℚ)/10000000) E E))) (N 32911 263288 ((500019:ℚ)/500000) (N 24007 400000 ((10000467:ℚ)/10000000) (N 23977 400000 ((2500117:ℚ)/2500000) (N 23473 400000 ((10000477:ℚ)/10000000) E E) E) (N 27763 400000 ((10000411:ℚ)/10000000) (N 24547 400000 ((5000229:ℚ)/5000000) E E) E)) (N 39877 400000 ((10000301:ℚ)/10000000) (N 36277 400000 ((5000163:ℚ)/5000000) (N 34543 276344 ((5000181:ℚ)/5000000) E E) E) (N 46093 368744 ((625017:ℚ)/625000) E E)))) (N 94993 400000 ((2500039:ℚ)/2500000) (N 57037 144930 ((5000157:ℚ)/5000000) (N 49927 400000 ((10000251:ℚ)/10000000) (N 49663 397304 ((2500063:ℚ)/2500000) (N 49057 400000 ((5000127:ℚ)/5000000) E E) E) (N 53593 400000 ((10000237:ℚ)/10000000) (N 53503 400000 ((10000237:ℚ)/10000000) E E) E)) (N 92383 400000 ((10000159:ℚ)/10000000) (N 78607 400000 ((5000089:ℚ)/5000000) (N 76471 172416 ((10000247:ℚ)/10000000) E E) E) (N 94291 400000 ((10000157:ℚ)/10000000) E E))) (N 147583 400000 ((5000059:ℚ)/5000000) (N 127033 400000 ((10000129:ℚ)/10000000) (N 117127 400000 ((1250017:ℚ)/1250000) (N 114073 400000 ((5000069:ℚ)/5000000) E E) E) (N 144847 400000 ((250003:ℚ)/250000) (N 131071 400000 ((10000127:ℚ)/10000000) E E) E)) (N 184831 369662 ((92416:ℚ)/92415) (N 160183 400000 ((10000113:ℚ)/10000000) (N 152941 400000 ((2500029:ℚ)/2500000) E E) E) (N 190387 400000 ((10000103:ℚ)/10000000) E E))))))
private def em_e5_79_97_no373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(79,12),(97,12),(121,10),(187,10),(209,10),(289,10),(323,10),(361,10),(869,8),(1067,8),(1331,8),(1343,8),(1501,8),(1649,6),(1843,6),(2057,6),(2299,6),(3179,6),(3553,6),(3971,6),(4913,6),(5491,6),(6137,6),(6241,6),(6859,4),(7663,4),(9409,4),(9559,4),(11737,4),(14641,4),(14773,4),(16511,4),(18139,4),(20273,4),(22627,4),(22831,4),(25289,2),(25517,2),(28033,2),(28519,2),(31331,2),(34969,2),(35017,2),(39083,2),(43681,2),(54043,2),(60401,2),(67507,2),(68651,2),(75449,2),(83521,2),(84293,2),(93347,2),(103499,0),(104329,0),(105149,0),(106097,0),(116603,0),(118579,0),(129107,0),(130271,0),(130321,0),(145597,0),(159953,0),(161051,0),(162503,0),(178771,0),(181621,0),(199529,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_97_no373 : checkWTreeK [11,17,19,79,97] [241,373,967] 0 1000 true true true false w_e5_79_97_no373 w_e5_79_97_no373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_97_no373 : checkLeaf5 [11,17,19,79,97] [241,373,967] true true true false w_e5_79_97_no373.lookup [241,967] false false true false true true [11,17,19,79,97] em_e5_79_97_no373 = true := by decide +kernel

open WTree in
private def w_e5_79_97_in373 : WTree :=
  (N 11551 438938 ((625057:ℚ)/625000) (N 1153 235297 ((10008759:ℚ)/10000000) (N 157 550 ((2525117:ℚ)/2500000) (N 61 7 ((62:ℚ)/61) (N 31 124 ((2622951:ℚ)/2500000) (N 13 7 ((14153153:ℚ)/13000000) (N 7 7 ((2021879:ℚ)/1625000) E E) E) (N 43 8236 ((2558761:ℚ)/2500000) (N 37 147 ((2603023:ℚ)/2500000) E E) E)) (N 103 1643 ((2021879:ℚ)/2000000) (N 73 18402 ((10138089:ℚ)/10000000) (N 67 4210 ((5077039:ℚ)/5000000) E E) E) (N 151 6407 ((10069369:ℚ)/10000000) (N 127 58312 ((5039543:ℚ)/5000000) E E) E))) (N 577 2286 ((5013053:ℚ)/5000000) (N 313 4373 ((501827:ℚ)/500000) (N 271 963 ((10057809:ℚ)/10000000) (N 193 2736 ((10059169:ℚ)/10000000) E E) E) (N 541 8542 ((10020831:ℚ)/10000000) (N 373 24482 ((10027629:ℚ)/10000000) E E) E)) (N 823 526318 ((10012189:ℚ)/10000000) (N 631 46085 ((10016283:ℚ)/10000000) (N 607 2354 ((2004999:ℚ)/2000000) E E) E) (N 1087 392159 ((10009251:ℚ)/10000000) E E)))) (N 5167 20307 ((10002921:ℚ)/10000000) (N 2503 34485 ((312643:ℚ)/312500) (N 1543 23955 ((10007317:ℚ)/10000000) (N 1291 90500 ((312749:ℚ)/312500) (N 1213 76631 ((5004253:ℚ)/5000000) E E) E) (N 2311 5234 ((1251019:ℚ)/1250000) (N 2143 232561 ((10004753:ℚ)/10000000) E E) E)) (N 4327 657704 ((5001171:ℚ)/5000000) (N 3001 46085 ((10003767:ℚ)/10000000) (N 2887 160002 ((10003589:ℚ)/10000000) E E) E) (N 4831 19014 ((10003123:ℚ)/10000000) (N 4621 12065 ((10003823:ℚ)/10000000) E E) E))) (N 9241 34785 ((5000829:ℚ)/5000000) (N 6277 23955 ((10002429:ℚ)/10000000) (N 5737 872024 ((10001767:ℚ)/10000000) (N 5503 454548 ((5000931:ℚ)/5000000) E E) E) (N 8191 31107 ((1250233:ℚ)/1250000) (N 6793 1200000 ((10001489:ℚ)/10000000) E E) E)) (N 10111 1200000 ((5000503:ℚ)/5000000) (N 9661 1200000 ((2500263:ℚ)/2500000) (N 9343 1200000 ((10001087:ℚ)/10000000) E E) E) (N 10333 1200000 ((2000197:ℚ)/2000000) E E))))) (N 114073 1200000 ((2000021:ℚ)/2000000) (N 34543 377361 ((10000343:ℚ)/10000000) (N 18481 591392 ((400023:ℚ)/400000) (N 12553 526318 ((2000167:ℚ)/2000000) (N 12343 839324 ((2000167:ℚ)/2000000) (N 12007 1200000 ((200017:ℚ)/200000) E E) E) (N 16381 622478 ((10000643:ℚ)/10000000) (N 14173 180183 ((10000817:ℚ)/10000000) E E) E)) (N 23977 1200000 ((5000217:ℚ)/5000000) (N 21487 1200000 ((10000483:ℚ)/10000000) (N 20023 250002 ((500029:ℚ)/500000) E E) E) (N 24547 785504 ((10000433:ℚ)/10000000) (N 24007 1200000 ((5000217:ℚ)/5000000) E E) E))) (N 53593 1200000 ((2500051:ℚ)/2500000) (N 49057 1200000 ((10000221:ℚ)/10000000) (N 46093 454548 ((10000261:ℚ)/10000000) (N 39877 1200000 ((2500067:ℚ)/2500000) E E) E) (N 49927 1200000 ((10000217:ℚ)/10000000) (N 49663 476193 ((2500061:ℚ)/2500000) E E) E)) (N 92383 1200000 ((80001:ℚ)/80000) (N 78607 1200000 ((625009:ℚ)/625000) (N 57037 190479 ((10000281:ℚ)/10000000) E E) E) (N 113383 907064 ((10000111:ℚ)/10000000) E E)))) (N 368743 1200000 ((2500011:ℚ)/2500000) (N 208657 1200000 ((2000013:ℚ)/2000000) (N 147583 1200000 ((2000017:ℚ)/2000000) (N 145723 1200000 ((5000043:ℚ)/5000000) (N 131071 1200000 ((10000093:ℚ)/10000000) E E) E) (N 184831 454548 ((10000099:ℚ)/10000000) (N 160183 1200000 ((125001:ℚ)/125000) E E) E)) (N 276343 1200000 ((10000053:ℚ)/10000000) (N 237157 1200000 ((10000059:ℚ)/10000000) (N 223681 1200000 ((5000031:ℚ)/5000000) E E) E) (N 295663 1200000 ((10000051:ℚ)/10000000) E E))) (N 438937 877874 ((219469:ℚ)/219468) (N 392767 1200000 ((10000043:ℚ)/10000000) (N 374203 1200000 ((2500011:ℚ)/2500000) (N 369661 1200000 ((2500011:ℚ)/2500000) E E) E) (N 408271 1200000 ((5000021:ℚ)/5000000) (N 397303 1200000 ((5000021:ℚ)/5000000) E E) E)) (N 524287 1048574 ((262144:ℚ)/262143) (N 477013 1200000 ((5000019:ℚ)/5000000) (N 475693 1200000 ((5000019:ℚ)/5000000) E E) E) (N 591391 1182782 ((295696:ℚ)/295695) E E))))))
private def em_e5_79_97_in373 : List (ℕ × ℕ) := [(1,20),(11,16),(17,16),(19,14),(79,12),(97,12),(121,12),(187,12),(209,12),(289,12),(323,10),(361,10),(869,10),(1067,10),(1331,8),(1343,8),(1501,8),(1649,8),(1843,8),(2057,8),(2299,8),(3179,8),(3553,8),(3971,8),(4913,6),(5491,6),(6137,6),(6241,6),(6859,6),(7663,6),(9409,6),(9559,6),(11737,6),(14641,6),(14773,6),(16511,6),(18139,6),(20273,4),(22627,4),(22831,4),(25289,4),(25517,4),(28033,4),(28519,4),(31331,4),(34969,4),(35017,4),(39083,4),(43681,4),(54043,4),(60401,4),(67507,4),(68651,4),(75449,2),(83521,2),(84293,2),(93347,2),(103499,2),(104329,2),(105149,2),(106097,2),(116603,2),(118579,2),(129107,2),(130271,2),(130321,2),(145597,2),(159953,2),(161051,2),(162503,2),(178771,2),(181621,2),(199529,2),(223003,2),(248897,2),(251141,2),(278179,2),(280687,2),(308363,0),(313709,0),(344641,0),(384659,0),(385187,0),(388127,0),(429913,0),(433789,0),(476561,0),(480491,0),(484823,0),(493039,0),(532627,0),(541861,0),(594473,0),(595289,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_97_in373 : checkWTreeK [11,17,19,79,97] [241,967] 0 1000 true true true true w_e5_79_97_in373 w_e5_79_97_in373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_97_in373 : checkLeaf5 [11,17,19,79,97] [241,967] true true true true w_e5_79_97_in373.lookup [241,967] false false true false true true [11,17,19,79,97] em_e5_79_97_in373 = true := by decide +kernel

open WTree in
private def w_e5_79_83_hi : WTree :=
  (N 39877 1600000 ((1250033:ℚ)/1250000) (N 4597 1600000 ((2500547:ℚ)/2500000) (N 577 2287 ((5013051:ℚ)/5000000) (N 127 59000 ((5039541:ℚ)/5000000) (N 43 8250 ((63969:ℚ)/62500) (N 31 110 ((10514037:ℚ)/10000000) (N 13 7 ((221144:ℚ)/203125) (N 7 7 ((252736:ℚ)/203125) E E) E) (N 37 147 ((10412089:ℚ)/10000000) E E)) (N 73 18453 ((5069043:ℚ)/5000000) (N 67 4181 ((79329:ℚ)/78125) (N 61 946 ((10185473:ℚ)/10000000) E E) E) (N 103 1637 ((15796:ℚ)/15625) E E))) (N 313 4374 ((10036539:ℚ)/10000000) (N 241 12109 ((10043153:ℚ)/10000000) (N 157 550 ((5050233:ℚ)/5000000) (N 151 6364 ((1006939:ℚ)/1000000) E E) E) (N 271 961 ((2011569:ℚ)/2000000) E E)) (N 487 30537 ((10021191:ℚ)/10000000) (N 373 24482 ((10027629:ℚ)/10000000) (N 331 847 ((2010791:ℚ)/2000000) E E) E) (N 541 8413 ((10020867:ℚ)/10000000) E E)))) (N 1321 20858 ((1000853:ℚ)/1000000) (N 967 3747 ((1251961:ℚ)/1250000) (N 661 2347 ((1252959:ℚ)/1250000) (N 631 46514 ((10016279:ℚ)/10000000) (N 607 2355 ((10024991:ℚ)/10000000) E E) E) (N 823 243905 ((10012233:ℚ)/10000000) E E)) (N 1213 77824 ((5004251:ℚ)/5000000) (N 1153 246916 ((2001751:ℚ)/2000000) (N 1087 425534 ((10009247:ℚ)/10000000) E E) E) (N 1291 92168 ((2501991:ℚ)/2500000) E E))) (N 2503 34545 ((400183:ℚ)/400000) (N 2143 168070 ((5002393:ℚ)/5000000) (N 1933 119763 ((10005341:ℚ)/10000000) (N 1327 80648 ((1250973:ℚ)/1250000) E E) E) (N 2311 5234 ((1251019:ℚ)/1250000) E E)) (N 3343 202023 ((10003091:ℚ)/10000000) (N 3001 46514 ((10003763:ℚ)/10000000) (N 2887 165292 ((2000717:ℚ)/2000000) E E) E) (N 4327 303033 ((5001189:ℚ)/5000000) E E))))) (N 12553 588238 ((10000831:ℚ)/10000000) (N 9157 35781 ((2500413:ℚ)/2500000) (N 5503 500002 ((5000929:ℚ)/5000000) (N 5167 20390 ((10002917:ℚ)/10000000) (N 4831 18642 ((1250393:ℚ)/1250000) (N 4621 12065 ((10003823:ℚ)/10000000) E E) E) (N 5323 259743 ((2500489:ℚ)/2500000) E E)) (N 6793 1195568 ((10001489:ℚ)/10000000) (N 6277 24070 ((400097:ℚ)/400000) (N 5737 872024 ((10001767:ℚ)/10000000) E E) E) (N 8191 31107 ((1250233:ℚ)/1250000) E E))) (N 10333 1600000 ((10000981:ℚ)/10000000) (N 9661 540543 ((10001073:ℚ)/10000000) (N 9343 1476194 ((2500271:ℚ)/2500000) (N 9241 34785 ((5000829:ℚ)/5000000) E E) E) (N 10111 571431 ((400041:ℚ)/400000) E E)) (N 11551 438938 ((625057:ℚ)/625000) (N 11287 43106 ((10001351:ℚ)/10000000) (N 10567 1600000 ((10000959:ℚ)/10000000) E E) E) (N 12007 1600000 ((5000423:ℚ)/5000000) E E)))) (N 21487 1600000 ((5000239:ℚ)/5000000) (N 16411 689658 ((10000639:ℚ)/10000000) (N 15583 1600000 ((2000131:ℚ)/2000000) (N 14173 180183 ((10000817:ℚ)/10000000) (N 13903 625002 ((625047:ℚ)/625000) E E) E) (N 16381 622478 ((10000643:ℚ)/10000000) E E)) (N 20023 253167 ((10000579:ℚ)/10000000) (N 18481 591392 ((400023:ℚ)/400000) (N 18313 1600000 ((10000559:ℚ)/10000000) E E) E) (N 21247 1600000 ((2500121:ℚ)/2500000) E E))) (N 26227 87722 ((1000061:ℚ)/1000000) (N 24007 1600000 ((1000043:ℚ)/1000000) (N 23977 1600000 ((1000043:ℚ)/1000000) (N 22573 993213 ((625029:ℚ)/625000) E E) E) (N 24547 785504 ((10000433:ℚ)/10000000) E E)) (N 34543 408166 ((10000339:ℚ)/10000000) (N 32911 285717 ((5000187:ℚ)/5000000) (N 27763 1054994 ((500019:ℚ)/500000) E E) E) (N 34693 1600000 ((10000301:ℚ)/10000000) E E)))))) (N 237157 1600000 ((2000011:ℚ)/2000000) (N 104911 327871 ((10000157:ℚ)/10000000) (N 57037 198022 ((10000277:ℚ)/10000000) (N 49927 1597664 ((10000213:ℚ)/10000000) (N 47497 169494 ((10000329:ℚ)/10000000) (N 46093 500002 ((10000257:ℚ)/10000000) (N 42463 1600000 ((1250031:ℚ)/1250000) E E) E) (N 49057 1600000 ((10000217:ℚ)/10000000) E E)) (N 53593 1600000 ((50001:ℚ)/50000) (N 53503 555558 ((10000223:ℚ)/10000000) (N 52453 540543 ((2500057:ℚ)/2500000) E E) E) (N 53617 1600000 ((50001:ℚ)/50000) E E))) (N 92383 1600000 ((10000121:ℚ)/10000000) (N 78607 1600000 ((500007:ℚ)/500000) (N 76471 243905 ((10000213:ℚ)/10000000) (N 73453 666669 ((10000167:ℚ)/10000000) E E) E) (N 84991 1600000 ((10000131:ℚ)/10000000) E E)) (N 95947 1600000 ((10000117:ℚ)/10000000) (N 94993 1600000 ((5000059:ℚ)/5000000) (N 94291 1600000 ((10000119:ℚ)/10000000) E E) E) (N 100927 1600000 ((625007:ℚ)/625000) E E)))) (N 147583 1600000 ((10000081:ℚ)/10000000) (N 127033 1016264 ((10000099:ℚ)/10000000) (N 117127 1600000 ((5000049:ℚ)/5000000) (N 114073 1600000 ((10000101:ℚ)/10000000) (N 113383 907064 ((10000111:ℚ)/10000000) E E) E) (N 119851 958809 ((2000021:ℚ)/2000000) E E)) (N 144847 1600000 ((5000041:ℚ)/5000000) (N 144253 1600000 ((5000041:ℚ)/5000000) (N 131071 1600000 ((10000089:ℚ)/10000000) E E) E) (N 145723 1600000 ((5000041:ℚ)/5000000) E E))) (N 190387 1600000 ((5000033:ℚ)/5000000) (N 160687 1600000 ((400003:ℚ)/400000) (N 160183 1281464 ((10000079:ℚ)/10000000) (N 152941 1223528 ((5000041:ℚ)/5000000) E E) E) (N 184831 500002 ((2000019:ℚ)/2000000) E E)) (N 220447 555558 ((5000041:ℚ)/5000000) (N 209821 1600000 ((10000061:ℚ)/10000000) (N 208657 1600000 ((10000061:ℚ)/10000000) E E) E) (N 234211 588238 ((10000077:ℚ)/10000000) E E))))) (N 468421 1600000 ((5000017:ℚ)/5000000) (N 383791 1600000 ((10000039:ℚ)/10000000) (N 295663 1600000 ((10000047:ℚ)/10000000) (N 276343 1600000 ((10000049:ℚ)/10000000) (N 263287 625002 ((1000007:ℚ)/1000000) (N 241603 1600000 ((5000027:ℚ)/5000000) E E) E) (N 279751 1600000 ((10000049:ℚ)/10000000) E E)) (N 369661 1600000 ((250001:ℚ)/250000) (N 368743 1600000 ((250001:ℚ)/250000) (N 341461 1600000 ((5000021:ℚ)/5000000) E E) E) (N 374203 1600000 ((250001:ℚ)/250000) E E))) (N 428023 1600000 ((2500009:ℚ)/2500000) (N 419623 1600000 ((10000037:ℚ)/10000000) (N 408271 1600000 ((10000037:ℚ)/10000000) (N 392767 1600000 ((5000019:ℚ)/5000000) E E) E) (N 425083 1600000 ((10000037:ℚ)/10000000) E E)) (N 440893 1600000 ((2500009:ℚ)/2500000) (N 438937 877874 ((219469:ℚ)/219468) (N 432343 1600000 ((2500009:ℚ)/2500000) E E) E) (N 444883 1600000 ((2000007:ℚ)/2000000) E E)))) (N 622477 1244954 ((311239:ℚ)/311238) (N 526573 1600000 ((312501:ℚ)/312500) (N 498331 1600000 ((10000033:ℚ)/10000000) (N 477013 1600000 ((5000017:ℚ)/5000000) (N 468451 1600000 ((5000017:ℚ)/5000000) E E) E) (N 524287 1048574 ((262144:ℚ)/262143) E E)) (N 587623 1600000 ((1000003:ℚ)/1000000) (N 561373 1600000 ((10000031:ℚ)/10000000) (N 528313 1600000 ((312501:ℚ)/312500) E E) E) (N 591391 1182782 ((295696:ℚ)/295695) E E))) (N 730591 1461182 ((365296:ℚ)/365295) (N 702847 1405694 ((351424:ℚ)/351423) (N 650011 1300022 ((325006:ℚ)/325005) (N 623617 1600000 ((10000029:ℚ)/10000000) E E) E) (N 722431 1600000 ((10000027:ℚ)/10000000) E E)) (N 763267 1600000 ((5000013:ℚ)/5000000) (N 739327 1600000 ((10000027:ℚ)/10000000) E E) (N 785503 1600000 ((392752:ℚ)/392751) E E)))))))
private def em_e5_79_83_hi : List (ℕ × ℕ) := [(1,20),(11,16),(17,16),(19,16),(79,14),(83,14),(121,12),(187,12),(209,12),(289,12),(323,12),(361,12),(869,10),(913,10),(1331,10),(1343,10),(1411,10),(1501,10),(1577,8),(2057,8),(2299,8),(3179,8),(3553,8),(3971,8),(4913,8),(5491,8),(6137,8),(6241,8),(6557,6),(6859,6),(6889,6),(9559,6),(10043,6),(14641,6),(14773,6),(15521,6),(16511,6),(17347,6),(22627,6),(22831,6),(23987,6),(25289,4),(25517,4),(26809,4),(28519,4),(29963,4),(34969,4),(39083,4),(43681,4),(54043,4),(60401,4),(67507,4),(68651,4),(72127,4),(75449,4),(75779,4),(83521,4),(93347,4),(104329,2),(105149,2),(106097,2),(110473,2),(111469,2),(116603,2),(117113,2),(118579,2),(124583,2),(130321,2),(130891,2),(161051,2),(162503,2),(170731,2),(181621,2),(190817,2),(248897,2),(251141,2),(263857,2),(278179,2),(280687,2),(294899,2),(313709,2),(329593,2),(384659,2),(388127,2),(407779,0),(429913,0),(433789,0),(455753,0),(480491,0),(484823,0),(493039,0),(509371,0),(518003,0),(541861,0),(544231,0),(569297,0),(571787,0),(594473,0),(664411,0),(742577,0),(755161,0),(793397,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_83_hi : checkWTreeK [11,17,19,79,83] [] 0 1000 true true false false w_e5_79_83_hi w_e5_79_83_hi = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_83_hi : checkLeaf5 [11,17,19,79,83] [] true true false false w_e5_79_83_hi.lookup [] false true true false true true [11,17,19,79,83] em_e5_79_83_hi = true := by decide +kernel

open WTree in
private def w_e5_79_83_no373 : WTree :=
  (N 11551 400000 ((2500229:ℚ)/2500000) (N 1321 20063 ((1251071:ℚ)/1250000) (N 271 959 ((5028941:ℚ)/5000000) (N 67 4148 ((203083:ℚ)/200000) (N 37 147 ((10412127:ℚ)/10000000) (N 13 7 ((35383173:ℚ)/32500000) (N 7 7 ((5054739:ℚ)/4062500) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 8196 ((639691:ℚ)/625000) E E) E)) (N 127 54498 ((10079111:ℚ)/10000000) (N 103 1632 ((5054739:ℚ)/5000000) (N 73 17844 ((10138123:ℚ)/10000000) E E) E) (N 157 549 ((10100501:ℚ)/10000000) (N 151 6338 ((2517351:ℚ)/2500000) E E) E))) (N 661 2337 ((1002371:ℚ)/1000000) (N 577 2277 ((10026139:ℚ)/10000000) (N 331 846 ((5026997:ℚ)/5000000) (N 313 4342 ((10036573:ℚ)/10000000) E E) (N 541 8284 ((1252613:ℚ)/1250000) E E)) (N 631 42738 ((10016317:ℚ)/10000000) (N 607 2351 ((5012503:ℚ)/5000000) E E) E)) (N 1153 169494 ((1251099:ℚ)/1250000) (N 1087 295664 ((2502317:ℚ)/2500000) (N 823 166669 ((10012271:ℚ)/10000000) E E) E) (N 1291 78743 ((10008001:ℚ)/10000000) (N 1213 73532 ((10008517:ℚ)/10000000) E E) E)))) (N 5323 234212 ((2000393:ℚ)/2000000) (N 3343 155041 ((10003121:ℚ)/10000000) (N 2503 32629 ((10004609:ℚ)/10000000) (N 2143 127391 ((1250603:ℚ)/1250000) (N 1327 69933 ((10007823:ℚ)/10000000) E E) (N 2311 5211 ((10008169:ℚ)/10000000) E E)) (N 3001 42829 ((50019:ℚ)/50000) (N 2887 125789 ((10003623:ℚ)/10000000) E E) E)) (N 4621 11943 ((15631:ℚ)/15625) (N 4597 400000 ((5001113:ℚ)/5000000) (N 4327 194177 ((2000483:ℚ)/2000000) E E) E) (N 5167 19649 ((5001477:ℚ)/5000000) (N 4831 18419 ((10003157:ℚ)/10000000) E E) E))) (N 9343 400000 ((10001121:ℚ)/10000000) (N 6793 400000 ((10001523:ℚ)/10000000) (N 5737 400000 ((5000897:ℚ)/5000000) (N 5503 374204 ((10001871:ℚ)/10000000) E E) (N 6277 23615 ((10002441:ℚ)/10000000) E E)) (N 9241 33786 ((400067:ℚ)/400000) (N 8191 30260 ((5000941:ℚ)/5000000) E E) E)) (N 10333 400000 ((5000509:ℚ)/5000000) (N 10111 400000 ((125013:ℚ)/125000) (N 9661 400000 ((5000543:ℚ)/5000000) E E) E) (N 11287 40488 ((10001381:ℚ)/10000000) (N 10567 400000 ((10000997:ℚ)/10000000) E E) E))))) (N 53593 400000 ((10000237:ℚ)/10000000) (N 26227 82990 ((10000623:ℚ)/10000000) (N 21247 400000 ((10000521:ℚ)/10000000) (N 16381 400000 ((10000661:ℚ)/10000000) (N 12553 400000 ((10000847:ℚ)/10000000) (N 12007 400000 ((10000883:ℚ)/10000000) E E) (N 13903 400000 ((1000077:ℚ)/1000000) E E)) (N 20023 176994 ((10000613:ℚ)/10000000) (N 18481 400000 ((625037:ℚ)/625000) E E) E)) (N 23977 400000 ((2500117:ℚ)/2500000) (N 22573 400000 ((5000247:ℚ)/5000000) (N 21487 400000 ((2500129:ℚ)/2500000) E E) E) (N 24547 400000 ((5000229:ℚ)/5000000) (N 24007 400000 ((10000467:ℚ)/10000000) E E) E))) (N 46093 368744 ((625017:ℚ)/625000) (N 34693 400000 ((10000339:ℚ)/10000000) (N 32911 263288 ((500019:ℚ)/500000) (N 27763 400000 ((10000411:ℚ)/10000000) E E) (N 34543 276344 ((5000181:ℚ)/5000000) E E)) (N 42463 400000 ((5000143:ℚ)/5000000) (N 39877 400000 ((10000301:ℚ)/10000000) E E) E)) (N 49927 400000 ((10000251:ℚ)/10000000) (N 49057 400000 ((5000127:ℚ)/5000000) (N 47497 128208 ((10000367:ℚ)/10000000) E E) E) (N 53503 400000 ((10000237:ℚ)/10000000) (N 52453 400000 ((10000241:ℚ)/10000000) E E) E)))) (N 117127 400000 ((1250017:ℚ)/1250000) (N 94291 400000 ((10000157:ℚ)/10000000) (N 78607 400000 ((5000089:ℚ)/5000000) (N 57037 144930 ((5000157:ℚ)/5000000) (N 53617 400000 ((10000237:ℚ)/10000000) E E) (N 76471 172416 ((10000247:ℚ)/10000000) E E)) (N 92383 400000 ((10000159:ℚ)/10000000) (N 84991 400000 ((1250021:ℚ)/1250000) E E) E)) (N 100927 400000 ((200003:ℚ)/200000) (N 95947 400000 ((2000031:ℚ)/2000000) (N 94993 400000 ((2500039:ℚ)/2500000) E E) E) (N 114073 400000 ((5000069:ℚ)/5000000) (N 104911 209823 ((52456:ℚ)/52455) E E) E))) (N 147583 400000 ((5000059:ℚ)/5000000) (N 131071 400000 ((10000127:ℚ)/10000000) (N 127033 400000 ((10000129:ℚ)/10000000) (N 119851 400000 ((5000067:ℚ)/5000000) E E) E) (N 144847 400000 ((250003:ℚ)/250000) (N 144253 400000 ((250003:ℚ)/250000) E E) E)) (N 160687 400000 ((10000113:ℚ)/10000000) (N 160183 400000 ((10000113:ℚ)/10000000) (N 152941 400000 ((2500029:ℚ)/2500000) E E) E) (N 190387 400000 ((10000103:ℚ)/10000000) (N 184831 369662 ((92416:ℚ)/92415) E E) E))))))
private def em_e5_79_83_no373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(79,12),(83,12),(121,10),(187,10),(209,10),(289,10),(323,10),(361,10),(869,8),(913,8),(1331,8),(1343,8),(1411,8),(1501,8),(1577,6),(2057,6),(2299,6),(3179,6),(3553,6),(3971,6),(4913,6),(5491,6),(6137,6),(6241,6),(6557,4),(6859,4),(6889,4),(9559,4),(10043,4),(14641,4),(14773,4),(15521,4),(16511,4),(17347,4),(22627,4),(22831,4),(23987,4),(25289,2),(25517,2),(26809,2),(28519,2),(29963,2),(34969,2),(39083,2),(43681,2),(54043,2),(60401,2),(67507,2),(68651,2),(72127,2),(75449,2),(75779,2),(83521,2),(93347,2),(104329,0),(105149,0),(106097,0),(110473,0),(111469,0),(116603,0),(117113,0),(118579,0),(124583,0),(130321,0),(130891,0),(161051,0),(162503,0),(170731,0),(181621,0),(190817,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_83_no373 : checkWTreeK [11,17,19,79,83] [241,373,967] 0 1000 true true true false w_e5_79_83_no373 w_e5_79_83_no373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_83_no373 : checkLeaf5 [11,17,19,79,83] [241,373,967] true true true false w_e5_79_83_no373.lookup [241,967] false false true false true true [11,17,19,79,83] em_e5_79_83_no373 = true := by decide +kernel

open WTree in
private def w_e5_79_83_in373 : WTree :=
  (N 18481 591392 ((400023:ℚ)/400000) (N 1327 79054 ((10007789:ℚ)/10000000) (N 313 4373 ((501827:ℚ)/500000) (N 67 4210 ((5077039:ℚ)/5000000) (N 37 147 ((2603023:ℚ)/2500000) (N 13 7 ((14153153:ℚ)/13000000) (N 7 7 ((2021879:ℚ)/1625000) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 8236 ((2558761:ℚ)/2500000) E E) E)) (N 151 6407 ((10069369:ℚ)/10000000) (N 103 1643 ((2021879:ℚ)/2000000) (N 73 18402 ((10138089:ℚ)/10000000) E E) (N 127 58312 ((5039543:ℚ)/5000000) E E)) (N 271 963 ((10057809:ℚ)/10000000) (N 157 550 ((2525117:ℚ)/2500000) E E) E))) (N 661 2346 ((10023677:ℚ)/10000000) (N 577 2286 ((5013053:ℚ)/5000000) (N 373 24482 ((10027629:ℚ)/10000000) (N 331 847 ((10053961:ℚ)/10000000) E E) (N 541 8542 ((10020831:ℚ)/10000000) E E)) (N 631 46085 ((10016283:ℚ)/10000000) (N 607 2354 ((2004999:ℚ)/2000000) E E) E)) (N 1213 76631 ((5004253:ℚ)/5000000) (N 1087 392159 ((10009251:ℚ)/10000000) (N 823 526318 ((10012189:ℚ)/10000000) E E) (N 1153 235297 ((10008759:ℚ)/10000000) E E)) (N 1321 20749 ((2001707:ℚ)/2000000) (N 1291 90500 ((312749:ℚ)/312500) E E) E)))) (N 8191 31107 ((1250233:ℚ)/1250000) (N 4621 12065 ((10003823:ℚ)/10000000) (N 2887 160002 ((10003589:ℚ)/10000000) (N 2311 5234 ((1251019:ℚ)/1250000) (N 2143 232561 ((10004753:ℚ)/10000000) E E) (N 2503 34485 ((312643:ℚ)/312500) E E)) (N 4327 657704 ((5001171:ℚ)/5000000) (N 3001 46085 ((10003767:ℚ)/10000000) E E) E)) (N 5737 872024 ((10001767:ℚ)/10000000) (N 5167 20307 ((10002921:ℚ)/10000000) (N 4831 19014 ((10003123:ℚ)/10000000) E E) (N 5503 454548 ((5000931:ℚ)/5000000) E E)) (N 6793 1200000 ((10001489:ℚ)/10000000) (N 6277 23955 ((10002429:ℚ)/10000000) E E) E))) (N 11287 43481 ((10001347:ℚ)/10000000) (N 10111 1200000 ((5000503:ℚ)/5000000) (N 9343 1200000 ((10001087:ℚ)/10000000) (N 9241 34785 ((5000829:ℚ)/5000000) E E) (N 9661 1200000 ((2500263:ℚ)/2500000) E E)) (N 10567 1200000 ((2500241:ℚ)/2500000) (N 10333 1200000 ((2000197:ℚ)/2000000) E E) E)) (N 12553 526318 ((2000167:ℚ)/2000000) (N 12007 1200000 ((200017:ℚ)/200000) (N 11551 438938 ((625057:ℚ)/625000) E E) E) (N 16381 622478 ((10000643:ℚ)/10000000) (N 14173 180183 ((10000817:ℚ)/10000000) E E) E))))) (N 119851 958809 ((2000021:ℚ)/2000000) (N 49927 1200000 ((10000217:ℚ)/10000000) (N 24547 785504 ((10000433:ℚ)/10000000) (N 22573 1200000 ((500023:ℚ)/500000) (N 21247 1200000 ((1250061:ℚ)/1250000) (N 20023 250002 ((500029:ℚ)/500000) E E) (N 21487 1200000 ((10000483:ℚ)/10000000) E E)) (N 24007 1200000 ((5000217:ℚ)/5000000) (N 23977 1200000 ((5000217:ℚ)/5000000) E E) E)) (N 42463 1200000 ((10000253:ℚ)/10000000) (N 34543 377361 ((10000343:ℚ)/10000000) (N 26227 86209 ((5000307:ℚ)/5000000) E E) (N 39877 1200000 ((2500067:ℚ)/2500000) E E)) (N 49057 1200000 ((10000221:ℚ)/10000000) (N 46093 454548 ((10000261:ℚ)/10000000) E E) E))) (N 92383 1200000 ((80001:ℚ)/80000) (N 57037 190479 ((10000281:ℚ)/10000000) (N 53593 1200000 ((2500051:ℚ)/2500000) (N 52453 487807 ((1250029:ℚ)/1250000) E E) (N 53617 1200000 ((2500051:ℚ)/2500000) E E)) (N 84991 1200000 ((2000027:ℚ)/2000000) (N 78607 1200000 ((625009:ℚ)/625000) E E) E)) (N 104911 307695 ((10000161:ℚ)/10000000) (N 100927 1200000 ((2500029:ℚ)/2500000) (N 95947 1200000 ((10000121:ℚ)/10000000) E E) E) (N 114073 1200000 ((2000021:ℚ)/2000000) (N 113383 907064 ((10000111:ℚ)/10000000) E E) E)))) (N 374203 1200000 ((2500011:ℚ)/2500000) (N 209821 1200000 ((2000013:ℚ)/2000000) (N 160183 1200000 ((125001:ℚ)/125000) (N 145723 1200000 ((5000043:ℚ)/5000000) (N 131071 1200000 ((10000093:ℚ)/10000000) E E) (N 147583 1200000 ((2000017:ℚ)/2000000) E E)) (N 208657 1200000 ((2000013:ℚ)/2000000) (N 184831 454548 ((10000099:ℚ)/10000000) E E) E)) (N 295663 1200000 ((10000051:ℚ)/10000000) (N 237157 1200000 ((10000059:ℚ)/10000000) (N 220447 500002 ((5000043:ℚ)/5000000) E E) (N 276343 1200000 ((10000053:ℚ)/10000000) E E)) (N 369661 1200000 ((2500011:ℚ)/2500000) (N 368743 1200000 ((2500011:ℚ)/2500000) E E) E))) (N 468451 1200000 ((10000039:ℚ)/10000000) (N 419623 1200000 ((10000041:ℚ)/10000000) (N 392767 1200000 ((10000043:ℚ)/10000000) (N 383791 1200000 ((10000043:ℚ)/10000000) E E) (N 408271 1200000 ((5000021:ℚ)/5000000) E E)) (N 440893 1200000 ((250001:ℚ)/250000) (N 438937 877874 ((219469:ℚ)/219468) E E) E)) (N 498331 1200000 ((10000037:ℚ)/10000000) (N 477013 1200000 ((5000019:ℚ)/5000000) (N 475693 1200000 ((5000019:ℚ)/5000000) E E) E) (N 591391 1182782 ((295696:ℚ)/295695) (N 524287 1048574 ((262144:ℚ)/262143) E E) E))))))
private def em_e5_79_83_in373 : List (ℕ × ℕ) := [(1,20),(11,16),(17,16),(19,14),(79,12),(83,12),(121,12),(187,12),(209,12),(289,12),(323,10),(361,10),(869,10),(913,10),(1331,8),(1343,8),(1411,8),(1501,8),(1577,8),(2057,8),(2299,8),(3179,8),(3553,8),(3971,8),(4913,6),(5491,6),(6137,6),(6241,6),(6557,6),(6859,6),(6889,6),(9559,6),(10043,6),(14641,6),(14773,6),(15521,6),(16511,6),(17347,6),(22627,4),(22831,4),(23987,4),(25289,4),(25517,4),(26809,4),(28519,4),(29963,4),(34969,4),(39083,4),(43681,4),(54043,4),(60401,4),(67507,4),(68651,4),(72127,4),(75449,2),(75779,2),(83521,2),(93347,2),(104329,2),(105149,2),(106097,2),(110473,2),(111469,2),(116603,2),(117113,2),(118579,2),(124583,2),(130321,2),(130891,2),(161051,2),(162503,2),(170731,2),(181621,2),(190817,2),(248897,2),(251141,2),(263857,2),(278179,2),(280687,2),(294899,2),(313709,0),(329593,0),(384659,0),(388127,0),(407779,0),(429913,0),(433789,0),(455753,0),(480491,0),(484823,0),(493039,0),(509371,0),(518003,0),(541861,0),(544231,0),(569297,0),(571787,0),(594473,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_79_83_in373 : checkWTreeK [11,17,19,79,83] [241,967] 0 1000 true true true true w_e5_79_83_in373 w_e5_79_83_in373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_79_83_in373 : checkLeaf5 [11,17,19,79,83] [241,967] true true true true w_e5_79_83_in373.lookup [241,967] false false true false true true [11,17,19,79,83] em_e5_79_83_in373 = true := by decide +kernel

open WTree in
private def w_e5_23_79_hi : WTree :=
  (N 94993 4000000 ((10000111:ℚ)/10000000) (N 9343 1666669 ((10001083:ℚ)/10000000) (N 1213 80002 ((2001699:ℚ)/2000000) (N 271 961 ((10057837:ℚ)/10000000) (N 67 4187 ((2030821:ℚ)/2000000) (N 37 147 ((1301511:ℚ)/1250000) (N 13 7 ((70766031:ℚ)/65000000) (N 7 7 ((10109433:ℚ)/8125000) E E) (N 31 110 ((5257017:ℚ)/5000000) E E)) (N 61 946 ((1018547:ℚ)/1000000) (N 43 8274 ((10235033:ℚ)/10000000) E E) E)) (N 151 6380 ((5034691:ℚ)/5000000) (N 103 1638 ((10109433:ℚ)/10000000) (N 73 18470 ((2027617:ℚ)/2000000) E E) (N 127 59526 ((10079079:ℚ)/10000000) E E)) (N 241 12161 ((5021573:ℚ)/5000000) (N 157 550 ((10100463:ℚ)/10000000) E E) E))) (N 607 2357 ((1253123:ℚ)/1250000) (N 487 30677 ((2505297:ℚ)/2500000) (N 367 1435 ((5020623:ℚ)/5000000) (N 313 4377 ((1254567:ℚ)/1250000) E E) (N 373 24633 ((1253453:ℚ)/1250000) E E)) (N 577 2289 ((5013047:ℚ)/5000000) (N 541 8441 ((10020859:ℚ)/10000000) E E) E)) (N 967 3752 ((10015681:ℚ)/10000000) (N 733 63094 ((250349:ℚ)/250000) (N 631 46841 ((2504069:ℚ)/2500000) E E) (N 823 266669 ((5006113:ℚ)/5000000) E E)) (N 1153 273975 ((10008747:ℚ)/10000000) (N 1087 188682 ((5004653:ℚ)/5000000) E E) E)))) (N 4621 12080 ((10003821:ℚ)/10000000) (N 2503 34725 ((2501143:ℚ)/2500000) (N 1933 125002 ((5002667:ℚ)/5000000) (N 1471 108698 ((10006983:ℚ)/10000000) (N 1291 95696 ((2501989:ℚ)/2500000) E E) (N 1747 106385 ((10005913:ℚ)/10000000) E E)) (N 2311 5237 ((200163:ℚ)/200000) (N 2143 178574 ((10004779:ℚ)/10000000) E E) E)) (N 4231 10802 ((1250527:ℚ)/1250000) (N 3001 46951 ((10003759:ℚ)/10000000) (N 2887 175441 ((5001789:ℚ)/5000000) E E) (N 3343 212768 ((5001543:ℚ)/5000000) E E)) (N 4597 666669 ((5001103:ℚ)/5000000) (N 4327 344830 ((1000237:ℚ)/1000000) E E) E))) (N 6793 1428574 ((10001487:ℚ)/10000000) (N 5503 625002 ((200037:ℚ)/200000) (N 5167 20557 ((10002909:ℚ)/10000000) (N 4831 18782 ((156299:ℚ)/156250) E E) (N 5323 285717 ((10001949:ℚ)/10000000) E E)) (N 6277 24274 ((5001209:ℚ)/5000000) (N 5737 833336 ((1250221:ℚ)/1250000) E E) E)) (N 8461 29853 ((2500463:ℚ)/2500000) (N 8191 31155 ((10001863:ℚ)/10000000) (N 6991 108698 ((2000323:ℚ)/2000000) E E) E) (N 9241 34907 ((1250207:ℚ)/1250000) (N 9157 36234 ((2000329:ℚ)/2000000) E E) E))))) (N 32251 2967092 ((10000317:ℚ)/10000000) (N 16411 909093 ((1250079:ℚ)/1250000) (N 12007 3265904 ((10000839:ℚ)/10000000) (N 10333 3864542 ((10000973:ℚ)/10000000) (N 9661 689658 ((2000213:ℚ)/2000000) (N 9613 571431 ((2500269:ℚ)/2500000) E E) (N 10111 689658 ((10001019:ℚ)/10000000) E E)) (N 11551 500002 ((5000453:ℚ)/5000000) (N 11131 1538464 ((625057:ℚ)/625000) E E) E)) (N 14173 188682 ((2500203:ℚ)/2500000) (N 12553 740743 ((1250103:ℚ)/1250000) (N 12511 740743 ((10000827:ℚ)/10000000) E E) (N 13903 833336 ((1250093:ℚ)/1250000) E E)) (N 16381 645164 ((5000321:ℚ)/5000000) (N 15583 1994624 ((2500163:ℚ)/2500000) E E) E))) (N 20101 294120 ((5000283:ℚ)/5000000) (N 18313 4000000 ((1250069:ℚ)/1250000) (N 16927 4000000 ((2500149:ℚ)/2500000) (N 16921 253167 ((1000067:ℚ)/1000000) E E) (N 17203 256413 ((500033:ℚ)/500000) E E)) (N 20023 263160 ((156259:ℚ)/156250) (N 18481 645164 ((10000573:ℚ)/10000000) E E) E)) (N 24547 1111114 ((5000213:ℚ)/5000000) (N 23977 2205884 ((10000427:ℚ)/10000000) (N 21487 1976804 ((2500119:ℚ)/2500000) E E) (N 24007 2208644 ((5000213:ℚ)/5000000) E E)) (N 27967 96621 ((2000113:ℚ)/2000000) (N 27763 1333336 ((1250047:ℚ)/1250000) E E) E)))) (N 55903 2459732 ((2500047:ℚ)/2500000) (N 49057 4000000 ((10000209:ℚ)/10000000) (N 39877 4000000 ((78127:ℚ)/78125) (N 33211 1262018 ((10000317:ℚ)/10000000) (N 32911 322583 ((5000183:ℚ)/5000000) E E) (N 34543 434785 ((625021:ℚ)/625000) E E)) (N 47497 180183 ((5000161:ℚ)/5000000) (N 46093 606063 ((40001:ℚ)/40000) E E) E)) (N 53503 689658 ((1250027:ℚ)/1250000) (N 49927 1666669 ((10000213:ℚ)/10000000) (N 49843 1894034 ((2500053:ℚ)/2500000) E E) (N 50047 1666669 ((2500053:ℚ)/2500000) E E)) (N 55897 4000000 ((1250023:ℚ)/1250000) (N 53593 2036535 ((10000197:ℚ)/10000000) E E) E))) (N 80407 263160 ((10000201:ℚ)/10000000) (N 73453 869568 ((62501:ℚ)/62500) (N 55933 714288 ((10000207:ℚ)/10000000) (N 55927 4000000 ((1250023:ℚ)/1250000) E E) (N 57037 215056 ((10000269:ℚ)/10000000) E E)) (N 78607 4000000 ((10000133:ℚ)/10000000) (N 76471 250002 ((10000211:ℚ)/10000000) E E) E)) (N 94207 4000000 ((625007:ℚ)/625000) (N 93103 1052634 ((10000127:ℚ)/10000000) (N 92383 3510554 ((5000057:ℚ)/5000000) E E) E) (N 94621 1052634 ((80001:ℚ)/80000) (N 94291 3583058 ((625007:ℚ)/625000) E E) E)))))) (N 527803 4000000 ((1250003:ℚ)/1250000) (N 276343 2210744 ((5000023:ℚ)/5000000) (N 160183 1538464 ((2500019:ℚ)/2500000) (N 131071 4000000 ((5000041:ℚ)/5000000) (N 114073 4000000 ((10000093:ℚ)/10000000) (N 111871 3579873 ((2000019:ℚ)/2000000) (N 100003 3800114 ((5000053:ℚ)/5000000) E E) (N 113383 1176473 ((5000053:ℚ)/5000000) E E)) (N 127033 1333336 ((5000047:ℚ)/5000000) (N 117127 4000000 ((10000091:ℚ)/10000000) E E) E)) (N 145723 4000000 ((5000037:ℚ)/5000000) (N 137623 4000000 ((5000039:ℚ)/5000000) (N 135367 4000000 ((10000079:ℚ)/10000000) E E) (N 144847 4000000 ((400003:ℚ)/400000) E E)) (N 152941 1428574 ((125001:ℚ)/125000) (N 147583 4000000 ((10000073:ℚ)/10000000) E E) E))) (N 208657 4000000 ((10000053:ℚ)/10000000) (N 190387 4000000 ((5000029:ℚ)/5000000) (N 160813 1538464 ((2500019:ℚ)/2500000) (N 160807 4000000 ((2500017:ℚ)/2500000) E E) (N 184831 606063 ((1250011:ℚ)/1250000) E E)) (N 200191 625002 ((5000041:ℚ)/5000000) (N 194671 4000000 ((10000057:ℚ)/10000000) E E) E)) (N 241603 1932824 ((2500013:ℚ)/2500000) (N 234211 740743 ((1000007:ℚ)/1000000) (N 211507 689658 ((10000077:ℚ)/10000000) E E) (N 237157 4000000 ((625003:ℚ)/625000) E E)) (N 275263 4000000 ((5000021:ℚ)/5000000) (N 263287 833336 ((5000031:ℚ)/5000000) E E) E)))) (N 425083 4000000 ((10000029:ℚ)/10000000) (N 374203 4000000 ((312501:ℚ)/312500) (N 365293 2922344 ((2000007:ℚ)/2000000) (N 305761 4000000 ((5000019:ℚ)/5000000) (N 279751 4000000 ((10000041:ℚ)/10000000) E E) (N 321631 2573048 ((10000039:ℚ)/10000000) E E)) (N 369661 4000000 ((10000033:ℚ)/10000000) (N 368743 4000000 ((10000033:ℚ)/10000000) E E) E)) (N 408271 3266168 ((10000031:ℚ)/10000000) (N 392767 4000000 ((10000031:ℚ)/10000000) (N 381937 4000000 ((312501:ℚ)/312500) E E) (N 400381 3203048 ((312501:ℚ)/312500) E E)) (N 423013 4000000 ((10000029:ℚ)/10000000) (N 422923 3383384 ((1000003:ℚ)/1000000) E E) E))) (N 465151 1250002 ((5000019:ℚ)/5000000) (N 442243 3537945 ((10000029:ℚ)/10000000) (N 432343 4000000 ((10000029:ℚ)/10000000) (N 428023 4000000 ((10000029:ℚ)/10000000) E E) (N 438937 1176473 ((250001:ℚ)/250000) E E)) (N 447463 3579704 ((2500007:ℚ)/2500000) (N 444883 3559064 ((10000029:ℚ)/10000000) E E) E)) (N 477013 3816104 ((10000027:ℚ)/10000000) (N 475417 4000000 ((10000027:ℚ)/10000000) (N 468421 4000000 ((10000027:ℚ)/10000000) E E) E) (N 526573 4000000 ((1250003:ℚ)/1250000) (N 524287 1333336 ((2000007:ℚ)/2000000) E E) E))))) (N 1114111 2228222 ((557056:ℚ)/557055) (N 744823 4000000 ((10000019:ℚ)/10000000) (N 623617 4000000 ((5000011:ℚ)/5000000) (N 587623 4000000 ((10000023:ℚ)/10000000) (N 561373 4000000 ((10000023:ℚ)/10000000) (N 528313 4000000 ((1250003:ℚ)/1250000) E E) (N 575551 4000000 ((10000023:ℚ)/10000000) E E)) (N 622477 1428574 ((10000031:ℚ)/10000000) (N 591391 1428574 ((10000031:ℚ)/10000000) E E) E)) (N 730591 1666669 ((5000013:ℚ)/5000000) (N 702847 1538464 ((2500007:ℚ)/2500000) (N 650011 1538464 ((10000029:ℚ)/10000000) E E) (N 712447 4000000 ((500001:ℚ)/500000) E E)) (N 739327 4000000 ((10000019:ℚ)/10000000) (N 730663 4000000 ((10000019:ℚ)/10000000) E E) E))) (N 995587 4000000 ((625001:ℚ)/625000) (N 877873 4000000 ((10000017:ℚ)/10000000) (N 785503 4000000 ((5000009:ℚ)/5000000) (N 756967 4000000 ((10000019:ℚ)/10000000) E E) (N 867577 4000000 ((10000017:ℚ)/10000000) E E)) (N 930301 4000000 ((625001:ℚ)/625000) (N 907063 4000000 ((10000017:ℚ)/10000000) E E) E)) (N 1054993 4000000 ((2000003:ℚ)/2000000) (N 1048573 4000000 ((2000003:ℚ)/2000000) (N 1016263 4000000 ((2000003:ℚ)/2000000) E E) E) (N 1083721 2167442 ((541861:ℚ)/541860) (N 1083391 4000000 ((2000003:ℚ)/2000000) E E) E)))) (N 1476193 4000000 ((2500003:ℚ)/2500000) (N 1281463 4000000 ((10000013:ℚ)/10000000) (N 1223527 4000000 ((5000007:ℚ)/5000000) (N 1182781 4000000 ((5000007:ℚ)/5000000) (N 1177087 4000000 ((5000007:ℚ)/5000000) E E) (N 1195567 4000000 ((5000007:ℚ)/5000000) E E)) (N 1262017 2524034 ((631009:ℚ)/631008) (N 1244953 4000000 ((5000007:ℚ)/5000000) E E) E)) (N 1405693 4000000 ((10000013:ℚ)/10000000) (N 1300021 4000000 ((10000013:ℚ)/10000000) (N 1286503 4000000 ((10000013:ℚ)/10000000) E E) (N 1346971 4000000 ((10000013:ℚ)/10000000) E E)) (N 1461181 4000000 ((2500003:ℚ)/2500000) (N 1424767 4000000 ((10000013:ℚ)/10000000) E E) E))) (N 1697551 3395102 ((848776:ℚ)/848775) (N 1644367 4000000 ((2500003:ℚ)/2500000) (N 1597663 4000000 ((2500003:ℚ)/2500000) (N 1510321 4000000 ((2500003:ℚ)/2500000) E E) (N 1601503 4000000 ((2500003:ℚ)/2500000) E E)) (N 1682383 4000000 ((10000011:ℚ)/10000000) (N 1659877 4000000 ((2500003:ℚ)/2500000) E E) E)) (N 1932823 4000000 ((966412:ℚ)/966411) (N 1894033 4000000 ((947017:ℚ)/947016) (N 1789951 4000000 ((10000011:ℚ)/10000000) E E) E) (N 1994623 4000000 ((997312:ℚ)/997311) (N 1976803 4000000 ((988402:ℚ)/988401) E E) E)))))))
private def em_e5_23_79_hi : List (ℕ × ℕ) := [(1,20),(11,18),(17,16),(19,16),(23,16),(79,14),(121,14),(187,14),(209,14),(253,12),(289,12),(323,12),(361,12),(391,12),(437,12),(529,12),(869,12),(1331,10),(1343,10),(1501,10),(1817,10),(2057,10),(2299,10),(2783,10),(3179,10),(3553,10),(3971,8),(4301,8),(4807,8),(4913,8),(5491,8),(5819,8),(6137,8),(6241,8),(6647,8),(6859,8),(7429,8),(8303,8),(8993,8),(9559,8),(10051,8),(12167,8),(14641,8),(14773,8),(16511,6),(19987,6),(22627,6),(22831,6),(25289,6),(25517,6),(28519,6),(30613,6),(30889,6),(34523,6),(34969,6),(39083,6),(41791,6),(43681,6),(47311,6),(52877,6),(54043,6),(60401,6),(64009,4),(67507,4),(68651,4),(73117,4),(75449,4),(81719,4),(83521,4),(91333,4),(93347,4),(98923,4),(104329,4),(105149,4),(106097,4),(110561,4),(112999,4),(116603,4),(118579,4),(126293,4),(130321,4),(133837,4),(141151,4),(143543,4),(152881,4),(157757,4),(161051,4),(162503,4),(170867,4),(181621,4),(190969,4),(206839,4),(219857,4),(231173,4),(248897,4),(251141,2),(278179,2),(279841,2),(280687,2),(313709,2),(336743,2),(339779,2),(379753,2),(384659,2),(388127,2),(429913,2),(433789,2),(459701,2),(480491,2),(484823,2),(493039,2),(520421,2),(525113,2),(541861,2),(581647,2),(586891,2),(594473,2),(655937,2),(664411,2),(704099,2),(710447,2),(742577,2),(755161,2),(794029,2),(804287,2),(829939,2),(898909,2),(918731,2),(961193,2),(1004663,0),(1026817,0),(1088153,0),(1147619,0),(1156639,0),(1167067,0),(1216171,0),(1242989,0),(1282633,0),(1304369,0),(1389223,0),(1419857,0),(1433531,0),(1472207,0),(1552661,0),(1578973,0),(1586899,0),(1681691,0),(1735327,0),(1771561,0),(1773593,0),(1787533,0),(1803649,0),(1879537,0),(1920983,0),(1982251,0),(1997831,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_23_79_hi : checkWTreeK [11,17,19,23,79] [] 0 1000 true true false false w_e5_23_79_hi w_e5_23_79_hi = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_23_79_hi : checkLeaf5 [11,17,19,23,79] [] true true false false w_e5_23_79_hi.lookup [] false true true false true true [11,17,19,23,79] em_e5_23_79_hi = true := by decide +kernel

open WTree in
private def w_e5_23_79_no373 : WTree :=
  (N 13903 400000 ((1000077:ℚ)/1000000) (N 2503 32629 ((10004609:ℚ)/10000000) (N 367 1431 ((2510323:ℚ)/2500000) (N 73 17844 ((10138123:ℚ)/10000000) (N 37 147 ((10412127:ℚ)/10000000) (N 13 7 ((35383173:ℚ)/32500000) (N 7 7 ((5054739:ℚ)/4062500) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 8196 ((639691:ℚ)/625000) E E) (N 67 4148 ((203083:ℚ)/200000) E E))) (N 157 549 ((10100501:ℚ)/10000000) (N 127 54498 ((10079111:ℚ)/10000000) (N 103 1632 ((5054739:ℚ)/5000000) E E) (N 151 6338 ((2517351:ℚ)/2500000) E E)) (N 313 4342 ((10036573:ℚ)/10000000) (N 271 959 ((5028941:ℚ)/5000000) E E) E))) (N 1153 169494 ((1251099:ℚ)/1250000) (N 631 42738 ((10016317:ℚ)/10000000) (N 577 2277 ((10026139:ℚ)/10000000) (N 541 8284 ((1252613:ℚ)/1250000) E E) (N 607 2351 ((5012503:ℚ)/5000000) E E)) (N 823 166669 ((10012271:ℚ)/10000000) (N 733 55404 ((2002801:ℚ)/2000000) E E) (N 1087 133336 ((200187:ℚ)/200000) E E))) (N 1747 87339 ((5002977:ℚ)/5000000) (N 1291 78743 ((10008001:ℚ)/10000000) (N 1213 73532 ((10008517:ℚ)/10000000) E E) (N 1471 87339 ((2501757:ℚ)/2500000) E E)) (N 2311 5211 ((10008169:ℚ)/10000000) (N 2143 127391 ((1250603:ℚ)/1250000) E E) E)))) (N 6991 87339 ((500083:ℚ)/500000) (N 4831 18419 ((10003157:ℚ)/10000000) (N 4231 10545 ((10004261:ℚ)/10000000) (N 3001 42829 ((50019:ℚ)/50000) (N 2887 125789 ((10003623:ℚ)/10000000) E E) (N 3343 155041 ((10003121:ℚ)/10000000) E E)) (N 4597 400000 ((5001113:ℚ)/5000000) (N 4327 194177 ((2000483:ℚ)/2000000) E E) (N 4621 11943 ((15631:ℚ)/15625) E E))) (N 5737 400000 ((5000897:ℚ)/5000000) (N 5323 234212 ((2000393:ℚ)/2000000) (N 5167 19649 ((5001477:ℚ)/5000000) E E) (N 5503 374204 ((10001871:ℚ)/10000000) E E)) (N 6793 400000 ((10001523:ℚ)/10000000) (N 6277 23615 ((10002441:ℚ)/10000000) E E) E))) (N 10111 400000 ((125013:ℚ)/125000) (N 9343 400000 ((10001121:ℚ)/10000000) (N 8461 27975 ((10001897:ℚ)/10000000) (N 8191 30260 ((5000941:ℚ)/5000000) E E) (N 9241 33786 ((400067:ℚ)/400000) E E)) (N 9661 400000 ((5000543:ℚ)/5000000) (N 9613 365294 ((1250137:ℚ)/1250000) E E) E)) (N 12007 400000 ((10000883:ℚ)/10000000) (N 11131 400000 ((10000949:ℚ)/10000000) (N 10333 400000 ((5000509:ℚ)/5000000) E E) (N 11551 400000 ((2500229:ℚ)/2500000) E E)) (N 12553 400000 ((10000847:ℚ)/10000000) (N 12511 400000 ((200017:ℚ)/200000) E E) E))))) (N 55927 400000 ((10000229:ℚ)/10000000) (N 32911 263288 ((500019:ℚ)/500000) (N 21487 400000 ((2500129:ℚ)/2500000) (N 17203 162604 ((2000141:ℚ)/2000000) (N 16921 161293 ((2000143:ℚ)/2000000) (N 16381 400000 ((10000661:ℚ)/10000000) E E) (N 16927 400000 ((10000641:ℚ)/10000000) E E)) (N 20023 176994 ((10000613:ℚ)/10000000) (N 18481 400000 ((625037:ℚ)/625000) E E) (N 20101 176994 ((10000611:ℚ)/10000000) E E))) (N 27763 400000 ((10000411:ℚ)/10000000) (N 24007 400000 ((10000467:ℚ)/10000000) (N 23977 400000 ((2500117:ℚ)/2500000) E E) (N 24547 400000 ((5000229:ℚ)/5000000) E E)) (N 32251 400000 ((10000361:ℚ)/10000000) (N 27967 87339 ((10000587:ℚ)/10000000) E E) E))) (N 49843 400000 ((10000251:ℚ)/10000000) (N 46093 368744 ((625017:ℚ)/625000) (N 34543 276344 ((5000181:ℚ)/5000000) (N 33211 400000 ((312511:ℚ)/312500) E E) (N 39877 400000 ((10000301:ℚ)/10000000) E E)) (N 49057 400000 ((5000127:ℚ)/5000000) (N 47497 128208 ((10000367:ℚ)/10000000) E E) E)) (N 53593 400000 ((10000237:ℚ)/10000000) (N 50047 400000 ((40001:ℚ)/40000) (N 49927 400000 ((10000251:ℚ)/10000000) E E) (N 53503 400000 ((10000237:ℚ)/10000000) E E)) (N 55903 400000 ((10000229:ℚ)/10000000) (N 55897 400000 ((10000229:ℚ)/10000000) E E) E)))) (N 117127 400000 ((1250017:ℚ)/1250000) (N 94207 400000 ((10000157:ℚ)/10000000) (N 78607 400000 ((5000089:ℚ)/5000000) (N 57037 144930 ((5000157:ℚ)/5000000) (N 55933 400000 ((10000229:ℚ)/10000000) E E) (N 76471 172416 ((10000247:ℚ)/10000000) E E)) (N 92383 400000 ((10000159:ℚ)/10000000) (N 80407 176994 ((5000119:ℚ)/5000000) E E) (N 93103 400000 ((5000079:ℚ)/5000000) E E))) (N 100003 400000 ((200003:ℚ)/200000) (N 94621 400000 ((2500039:ℚ)/2500000) (N 94291 400000 ((10000157:ℚ)/10000000) E E) (N 94993 400000 ((2500039:ℚ)/2500000) E E)) (N 114073 400000 ((5000069:ℚ)/5000000) (N 111871 400000 ((500007:ℚ)/500000) E E) E))) (N 152941 400000 ((2500029:ℚ)/2500000) (N 137623 400000 ((10000123:ℚ)/10000000) (N 131071 400000 ((10000127:ℚ)/10000000) (N 127033 400000 ((10000129:ℚ)/10000000) E E) (N 135367 400000 ((2500031:ℚ)/2500000) E E)) (N 147583 400000 ((5000059:ℚ)/5000000) (N 144847 400000 ((250003:ℚ)/250000) E E) E)) (N 184831 369662 ((92416:ℚ)/92415) (N 160807 400000 ((10000113:ℚ)/10000000) (N 160183 400000 ((10000113:ℚ)/10000000) E E) (N 160813 400000 ((10000113:ℚ)/10000000) E E)) (N 194671 400000 ((5000051:ℚ)/5000000) (N 190387 400000 ((10000103:ℚ)/10000000) E E) E))))))
private def em_e5_23_79_no373 : List (ℕ × ℕ) := [(1,18),(11,14),(17,14),(19,14),(23,14),(79,12),(121,10),(187,10),(209,10),(253,10),(289,10),(323,10),(361,10),(391,8),(437,8),(529,8),(869,8),(1331,8),(1343,8),(1501,8),(1817,6),(2057,6),(2299,6),(2783,6),(3179,6),(3553,6),(3971,6),(4301,6),(4807,6),(4913,6),(5491,6),(5819,6),(6137,6),(6241,6),(6647,4),(6859,4),(7429,4),(8303,4),(8993,4),(9559,4),(10051,4),(12167,4),(14641,4),(14773,4),(16511,4),(19987,4),(22627,4),(22831,4),(25289,2),(25517,2),(28519,2),(30613,2),(30889,2),(34523,2),(34969,2),(39083,2),(41791,2),(43681,2),(47311,2),(52877,2),(54043,2),(60401,2),(64009,2),(67507,2),(68651,2),(73117,2),(75449,2),(81719,2),(83521,2),(91333,2),(93347,2),(98923,2),(104329,0),(105149,0),(106097,0),(110561,0),(112999,0),(116603,0),(118579,0),(126293,0),(130321,0),(133837,0),(141151,0),(143543,0),(152881,0),(157757,0),(161051,0),(162503,0),(170867,0),(181621,0),(190969,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_23_79_no373 : checkWTreeK [11,17,19,23,79] [241,373,967] 0 1000 true true true false w_e5_23_79_no373 w_e5_23_79_no373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_23_79_no373 : checkLeaf5 [11,17,19,23,79] [241,373,967] true true true false w_e5_23_79_no373.lookup [241,967] false false true false true true [11,17,19,23,79] em_e5_23_79_no373 = true := by decide +kernel

open WTree in
private def w_e5_23_79_in373 : WTree :=
  (N 20101 253167 ((10000577:ℚ)/10000000) (N 2503 34485 ((312643:ℚ)/312500) (N 373 24482 ((10027629:ℚ)/10000000) (N 73 18402 ((10138089:ℚ)/10000000) (N 37 147 ((2603023:ℚ)/2500000) (N 13 7 ((14153153:ℚ)/13000000) (N 7 7 ((2021879:ℚ)/1625000) E E) (N 31 124 ((2622951:ℚ)/2500000) E E)) (N 61 7 ((62:ℚ)/61) (N 43 8236 ((2558761:ℚ)/2500000) E E) (N 67 4210 ((5077039:ℚ)/5000000) E E))) (N 157 550 ((2525117:ℚ)/2500000) (N 127 58312 ((5039543:ℚ)/5000000) (N 103 1643 ((2021879:ℚ)/2000000) E E) (N 151 6407 ((10069369:ℚ)/10000000) E E)) (N 313 4373 ((501827:ℚ)/500000) (N 271 963 ((10057809:ℚ)/10000000) E E) (N 367 1445 ((10041147:ℚ)/10000000) E E)))) (N 1153 235297 ((10008759:ℚ)/10000000) (N 631 46085 ((10016283:ℚ)/10000000) (N 577 2286 ((5013053:ℚ)/5000000) (N 541 8542 ((10020831:ℚ)/10000000) E E) (N 607 2354 ((2004999:ℚ)/2000000) E E)) (N 823 526318 ((10012189:ℚ)/10000000) (N 733 91746 ((10013861:ℚ)/10000000) E E) (N 1087 170943 ((10009317:ℚ)/10000000) E E))) (N 1747 102043 ((10005921:ℚ)/10000000) (N 1291 90500 ((312749:ℚ)/312500) (N 1213 76631 ((5004253:ℚ)/5000000) E E) (N 1471 102043 ((2001399:ℚ)/2000000) E E)) (N 2311 5234 ((1251019:ℚ)/1250000) (N 2143 232561 ((10004753:ℚ)/10000000) E E) E)))) (N 9241 34785 ((5000829:ℚ)/5000000) (N 5503 454548 ((5000931:ℚ)/5000000) (N 4327 657704 ((5001171:ℚ)/5000000) (N 3001 46085 ((10003767:ℚ)/10000000) (N 2887 160002 ((10003589:ℚ)/10000000) E E) (N 4231 10732 ((2501057:ℚ)/2500000) E E)) (N 4831 19014 ((10003123:ℚ)/10000000) (N 4621 12065 ((10003823:ℚ)/10000000) E E) (N 5167 20307 ((10002921:ℚ)/10000000) E E))) (N 6991 102043 ((10001627:ℚ)/10000000) (N 6277 23955 ((10002429:ℚ)/10000000) (N 5737 555558 ((500089:ℚ)/500000) E E) (N 6793 1200000 ((10001489:ℚ)/10000000) E E)) (N 8461 29328 ((1250233:ℚ)/1250000) (N 8191 31107 ((1250233:ℚ)/1250000) E E) E))) (N 12553 526318 ((2000167:ℚ)/2000000) (N 10333 1200000 ((2000197:ℚ)/2000000) (N 9661 1200000 ((2500263:ℚ)/2500000) (N 9343 1200000 ((10001087:ℚ)/10000000) E E) (N 10111 930213 ((10001011:ℚ)/10000000) E E)) (N 12007 1200000 ((200017:ℚ)/200000) (N 11551 438938 ((625057:ℚ)/625000) E E) (N 12511 526318 ((5000419:ℚ)/5000000) E E))) (N 16927 1200000 ((312519:ℚ)/312500) (N 16381 622478 ((10000643:ℚ)/10000000) (N 14173 180183 ((10000817:ℚ)/10000000) E E) (N 16921 219783 ((5000341:ℚ)/5000000) E E)) (N 20023 250002 ((500029:ℚ)/500000) (N 18481 591392 ((400023:ℚ)/400000) E E) E))))) (N 145723 1200000 ((5000043:ℚ)/5000000) (N 55897 1200000 ((2500049:ℚ)/2500000) (N 39877 1200000 ((2500067:ℚ)/2500000) (N 24547 785504 ((10000433:ℚ)/10000000) (N 23977 1200000 ((5000217:ℚ)/5000000) (N 21487 1200000 ((10000483:ℚ)/10000000) E E) (N 24007 1200000 ((5000217:ℚ)/5000000) E E)) (N 33211 1200000 ((5000159:ℚ)/5000000) (N 27967 91327 ((10000577:ℚ)/10000000) E E) (N 34543 377361 ((10000343:ℚ)/10000000) E E))) (N 49927 1200000 ((10000217:ℚ)/10000000) (N 49057 1200000 ((10000221:ℚ)/10000000) (N 46093 454548 ((10000261:ℚ)/10000000) E E) (N 49843 1200000 ((5000109:ℚ)/5000000) E E)) (N 53593 1200000 ((2500051:ℚ)/2500000) (N 50047 1200000 ((10000217:ℚ)/10000000) E E) E))) (N 94207 1200000 ((10000123:ℚ)/10000000) (N 57037 190479 ((10000281:ℚ)/10000000) (N 55927 1200000 ((2500049:ℚ)/2500000) (N 55903 1200000 ((2500049:ℚ)/2500000) E E) (N 55933 500002 ((10000219:ℚ)/10000000) E E)) (N 80407 253167 ((2500051:ℚ)/2500000) (N 78607 1200000 ((625009:ℚ)/625000) E E) (N 92383 1200000 ((80001:ℚ)/80000) E E))) (N 114073 1200000 ((2000021:ℚ)/2000000) (N 111871 1200000 ((10000107:ℚ)/10000000) (N 100003 1200000 ((10000117:ℚ)/10000000) E E) (N 113383 907064 ((10000111:ℚ)/10000000) E E)) (N 135367 1200000 ((10000091:ℚ)/10000000) (N 131071 1200000 ((10000093:ℚ)/10000000) E E) E)))) (N 374203 1200000 ((2500011:ℚ)/2500000) (N 208657 1200000 ((2000013:ℚ)/2000000) (N 160813 1200000 ((10000079:ℚ)/10000000) (N 160183 1200000 ((125001:ℚ)/125000) (N 147583 1200000 ((2000017:ℚ)/2000000) E E) (N 160807 1200000 ((10000079:ℚ)/10000000) E E)) (N 194671 1200000 ((10000069:ℚ)/10000000) (N 184831 454548 ((10000099:ℚ)/10000000) E E) (N 200191 476193 ((2500023:ℚ)/2500000) E E))) (N 321631 1200000 ((625003:ℚ)/625000) (N 276343 1200000 ((10000053:ℚ)/10000000) (N 237157 1200000 ((10000059:ℚ)/10000000) E E) (N 305761 1200000 ((200001:ℚ)/200000) E E)) (N 369661 1200000 ((2500011:ℚ)/2500000) (N 368743 1200000 ((2500011:ℚ)/2500000) E E) E))) (N 475417 1200000 ((5000019:ℚ)/5000000) (N 408271 1200000 ((5000021:ℚ)/5000000) (N 392767 1200000 ((10000043:ℚ)/10000000) (N 381937 1200000 ((10000043:ℚ)/10000000) E E) (N 400381 1200000 ((5000021:ℚ)/5000000) E E)) (N 447463 1200000 ((250001:ℚ)/250000) (N 438937 877874 ((219469:ℚ)/219468) E E) (N 465151 930302 ((232576:ℚ)/232575) E E))) (N 527803 1200000 ((2500009:ℚ)/2500000) (N 477013 1200000 ((5000019:ℚ)/5000000) (N 475693 1200000 ((5000019:ℚ)/5000000) E E) (N 524287 1048574 ((262144:ℚ)/262143) E E)) (N 591391 1182782 ((295696:ℚ)/295695) (N 575551 1200000 ((287776:ℚ)/287775) E E) E))))))
private def em_e5_23_79_in373 : List (ℕ × ℕ) := [(1,20),(11,16),(17,16),(19,14),(23,14),(79,12),(121,12),(187,12),(209,12),(253,12),(289,12),(323,10),(361,10),(391,10),(437,10),(529,10),(869,10),(1331,8),(1343,8),(1501,8),(1817,8),(2057,8),(2299,8),(2783,8),(3179,8),(3553,8),(3971,8),(4301,8),(4807,6),(4913,6),(5491,6),(5819,6),(6137,6),(6241,6),(6647,6),(6859,6),(7429,6),(8303,6),(8993,6),(9559,6),(10051,6),(12167,6),(14641,6),(14773,6),(16511,6),(19987,4),(22627,4),(22831,4),(25289,4),(25517,4),(28519,4),(30613,4),(30889,4),(34523,4),(34969,4),(39083,4),(41791,4),(43681,4),(47311,4),(52877,4),(54043,4),(60401,4),(64009,4),(67507,4),(68651,4),(73117,4),(75449,2),(81719,2),(83521,2),(91333,2),(93347,2),(98923,2),(104329,2),(105149,2),(106097,2),(110561,2),(112999,2),(116603,2),(118579,2),(126293,2),(130321,2),(133837,2),(141151,2),(143543,2),(152881,2),(157757,2),(161051,2),(162503,2),(170867,2),(181621,2),(190969,2),(206839,2),(219857,2),(231173,2),(248897,2),(251141,2),(278179,2),(279841,2),(280687,2),(313709,0),(336743,0),(339779,0),(379753,0),(384659,0),(388127,0),(429913,0),(433789,0),(459701,0),(480491,0),(484823,0),(493039,0),(520421,0),(525113,0),(541861,0),(581647,0),(586891,0),(594473,0)]
set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_w_e5_23_79_in373 : checkWTreeK [11,17,19,23,79] [241,967] 0 1000 true true true true w_e5_23_79_in373 w_e5_23_79_in373 = true := by decide +kernel

set_option maxRecDepth 24000 in set_option maxHeartbeats 12000000 in
private theorem ok_l_e5_23_79_in373 : checkLeaf5 [11,17,19,23,79] [241,967] true true true true w_e5_23_79_in373.lookup [241,967] false false true false true true [11,17,19,23,79] em_e5_23_79_in373 = true := by decide +kernel



private theorem classify_five (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hn5 : ¬ 5 ∣ n) (haodd : padicValNat 2 n % 2 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : S.card = 5)
    (_hbound : ∀ p ∈ S, p < 1000000) :
    S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79} := by
  classical
  by_contra hnt
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  have ha3 : padicValNat 2 n % 3 ≠ 0 := by
    intro h0
    have hmod : n.factorization 2 % (2 * 3) = 3 := by omega
    have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      simpa using one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h9n : 9 ∣ 2 * n := h9.trans (hprod ▸ Finset.dvd_prod_of_mem _ h2pf)
    have h9n' : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n'
    omega
  have h3_2a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2, add_comm]
    exact three_dvd_two_pow_add_one haodd
  have hnot3 : ∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hpf hp2 h3p
    have hp_e2 : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpf⟩
    have hprod2 : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2pf,
          ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ hp_e2, ← mul_assoc]
      exact dvd_mul_right _ _
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3_2a h3p).trans hprod2
    have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    omega
  have hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2 := by
    intro q hq hq2 he hm
    apply hnot3 q hq hq2
    rw [he, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have ha23 : 23 ≤ padicValNat 2 n :=
    Erdos1052H2R3.a_ge_23_of_not_five hn hS (by omega) h3 haodd ha3 hsimp hn5
  have hnot5 : ∀ p ∈ n.primeFactors, ¬ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hpf h5p
    have h5_2n : 5 ∣ 2 * n := h5p.trans (hprod ▸ Finset.dvd_prod_of_mem _ hpf)
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n)
  have hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
    have r3 : r ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
      omega
    have r5 : r ≠ 5 := by
      rintro rfl
      exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans rsq)
    refine ⟨rp, ?_⟩
    by_contra hlt
    interval_cases r <;> first | omega | norm_num at rp
  have hS_pf : ∀ r ∈ S, r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := fun r hr => by
    obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩,
      (rp.pow_dvd_iff_le_factorization hn0).mp rsq⟩
  have hS_even : ∀ r ∈ S, (r % 3 = 2 ∨ r % 5 = 4) → n.factorization r % 2 = 0 := by
    intro r hr hmod
    have ⟨rpf, _⟩ := hS_pf r hr
    have hr7 := (hS7 r hr).2
    by_contra hodd
    have h1 : n.factorization r % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := r) h1
    rcases hmod with hm3 | hm5
    · exact hnot3 r rpf (by omega) ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 3 ∣ 1 + r ^ 1).trans hd)
    · exact hnot5 r rpf ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 5 ∣ 1 + r ^ 1).trans hd)
  have hS_eMin : ∀ r ∈ S, eMin false false r ≤ n.factorization r := by
    intro r hr
    have ⟨rpf, h2le⟩ := hS_pf r hr
    have hnot5_2 : (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := by
      intro h5m hmod
      have hd := one_add_pow_dvd_of_odd_mul (z := r) (e0 := 2) (by omega : n.factorization r % (2 * 2) = 2)
      have h5d : 5 ∣ 1 + r ^ 2 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
        rcases h5m with h | h <;> rw [h] <;> decide
      exact hnot5 r rpf (h5d.trans hd)
    dsimp only [eMin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · have hev := hS_even r hr (Or.inl h1.1)
      have hn4 := hnot5_2 h1.2
      omega
    · have hn4 := hnot5_2 h2.2
      omega
    · exact h2le
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    exact hout (Finset.mem_insert_of_mem ((hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩))
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hbase : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    exact ((Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)).symm ▸ hvn
  have E := kernel_balance hn h2n simp_exp
  have hf := facts hP_prime hbase E
  -- Case 1: 7 ∈ S
  by_cases h7S : 7 ∈ S
  · exact refute_Stage1 (by decide) w_1_default ok_tab_1 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
      hS_eMin (fun _ _ => by simp) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun h => Bool.noConfusion h) (fun _ _ _ => by simp) (fun _ _ => by simp)
      [7] (S.erase 7) 11 tree_t1 (List.nodup_singleton 7)
      (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 7 S, Finset.disjoint_empty_left _⟩)
      (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h7S)
      (fun r hr => by
        have hrS := Finset.mem_of_mem_erase hr
        have h7 := (hS7 r hrS).2
        have hpr := (hS7 r hrS).1
        have hne := Finset.ne_of_mem_erase hr
        by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
      ok_tree_t1
  have hS11 : ∀ r ∈ S, 11 ≤ r := by
    intro r hr
    have h7 := (hS7 r hr).2
    have hpr := (hS7 r hr).1
    have hne : r ≠ 7 := fun h => h7S (h ▸ hr)
    by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
  -- Case 2: 13 ∈ P
  by_cases h13P : 13 ∈ P
  · have h7N : 7 ∉ N := by simp [N, h7S]
    have h13S : 13 ∉ S := fun h => (Finset.mem_filter.mp h13P).2 (Finset.mem_insert_of_mem h)
    have hban7_P : ∀ p ∈ P, p = 13 ∨ p % 7 ≠ 6 := by
      intro p hp
      by_cases h13 : p = 13
      · exact Or.inl h13
      · right; intro hm
        have h7d : 7 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
        exact h13 (hf.2.2.1 7 (by decide) (by decide) h7N p hp 13 h13P h7d (by decide))
    have hsrc_mod4 : ∀ {q r : ℕ}, q ∈ S → n.factorization q % 4 = 2 →
        r.Prime → r ≠ 2 → r ∣ 1 + q ^ 2 → r ∈ n.primeFactors := by
      intro q r hqS hmod hr hr2 hrd
      have ⟨hqpf, _⟩ := hS_pf q hqS
      have hrn := Erdos1052H2R3.factor_dvd_n (d := 2) hn (hS7 q hqS).1
        (Nat.dvd_of_mem_primeFactors hqpf) hr hr2 hmod hrd
      exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    have hnot_11_61 : ¬ (11 ∈ S ∧ 61 ∈ S) := by
      rintro ⟨h11S, h61S⟩
      have h61nP : ∀ p ∈ P, p ∉ ([61] : List ℕ) := fun p hp hm =>
        (Finset.mem_filter.mp hp).2 (Finset.mem_insert_of_mem (List.mem_singleton.mp hm ▸ h61S))
      have h11_19 := refute_Stage1 (by decide) w_b_no61_default ok_tab_b_no61 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
        hS_eMin h61nP (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        (fun _ _ _ => by simp) (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
        [11] (S.erase 11) 17 tree_tb_no61 (List.nodup_singleton 11)
        (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
        (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11S)
        (fun r hr => by
          have hrS := Finset.mem_of_mem_erase hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne11 := Finset.ne_of_mem_erase hr; have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
        ok_tree_tb_no61
      rw [if_pos rfl] at h11_19
      have hsub : ({11, 17, 19, 61} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h11S
        · exact h11_19.2.1
        · exact h11_19.2.2
        · exact h61S
      have hto : ([11, 17, 19, 61] : List ℕ).toFinset = {11, 17, 19, 61} := by decide
      have hlo23 : ∀ r ∈ S \ {11, 17, 19, 61}, 23 ≤ r := by
        intro r hr
        obtain ⟨hrS, hnot4⟩ := Finset.mem_sdiff.mp hr
        have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
        have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
        by_contra hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot4
        interval_cases r <;> first | omega | norm_num at hpr
      have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19, 61] : List ℕ) ∨ (0 < 1 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (false = true → r ≠ 103)) := by
        intro r hr
        by_cases hm : r ∈ ([11, 17, 19, 61] : List ℕ)
        · exact Or.inl hm
        · right
          have hrsd : r ∈ S \ {11, 17, 19, 61} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto, List.mem_toFinset]; exact hm⟩
          exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun h => Bool.noConfusion h⟩
      exact refuteK ok_wt_no61 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
        (fun r hr => by rw [eMinK_eq_eMin]; exact hS_eMin r hr)
        (by rw [hto]; exact hsub) hsrc h61nP (fun _ => hban7_P) (fun h => Bool.noConfusion h)
        (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun _ _ _ => by simp)
        (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
        [11, 17, 19, 61] (S \ {11, 17, 19, 61}) 23 tk_no61 (by decide)
        (by rw [hto]; exact Finset.disjoint_sdiff)
        (by rw [hto]; exact Finset.union_sdiff_of_subset hsub)
        hlo23 ok_tk_no61
    have h43_of_11 : 11 ∈ S → 43 ∈ P := by
      intro h11S
      by_contra h43nP
      exact refute_Stage1 (by decide) w_b_default ok_tab_b hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
        hS_eMin (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        (fun p hp _ (hm : p ∈ ([43] : List ℕ)) => h43nP (List.mem_singleton.mp hm ▸ hp))
        (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
        [11] (S.erase 11) 17 tree_tb_no43 (List.nodup_singleton 11)
        (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
        (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11S)
        (fun r hr => by
          have hrS := Finset.mem_of_mem_erase hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne11 := Finset.ne_of_mem_erase hr; have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
        ok_tree_tb_no43
    have h11_eq2_facts : 11 ∈ S → n.factorization 11 = 2 →
        (∀ p ∈ P, ¬ 61 ∣ p + 1) ∧ (∀ p ∈ P, p ∉ ([241, 967] : List ℕ)) := by
      intro h11S he11
      have h61nS : 61 ∉ S := fun h => hnot_11_61 ⟨h11S, h⟩
      have h61nN : 61 ∉ N := by simp [N, h61nS]
      have h11_in : 11 ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, (hS_pf 11 h11S).1⟩, Finset.mem_insert_of_mem h11S⟩
      have h61K' : 61 ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
        (by rw [he11]; decide : 61 ∣ 1 + 11 ^ n.factorization 11).trans (Finset.dvd_prod_of_mem _ h11_in)
      have hleaf61 := hf.2.2.2.2.2.2.2 61 (by decide) (by decide) h61nN h61K'
      have h43P := h43_of_11 h11S
      have hno121 : ∀ p ∈ P, p ∉ ([241, 967] : List ℕ) := by
        intro p hpP hm
        have h121 : 121 ∣ p + 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have hne43 : p ≠ 43 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have h43pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
        have hppf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1
        have he43 : n.factorization 43 = 1 :=
          simp_exp 43 h43pf (by decide) (Finset.mem_filter.mp h43P).2
        have hep : n.factorization p = 1 :=
          simp_exp p hppf (hP_prime p hpP).2 (Finset.mem_filter.mp hpP).2
        have hpair : (1 + 43 ^ n.factorization 43) * (1 + p ^ n.factorization p) ∣ 2 * n := by
          rw [← hprod, ← Finset.mul_prod_erase _ _ h43pf,
              ← Finset.mul_prod_erase (n.primeFactors.erase 43) _ (Finset.mem_erase.mpr ⟨hne43, hppf⟩),
              ← mul_assoc]
          exact dvd_mul_right _ _
        have h11_3 : 11 ^ 3 ∣ 2 * n := by
          have hd1 : 11 ∣ 1 + 43 ^ n.factorization 43 := by rw [he43]; decide
          have hd2 : 121 ∣ 1 + p ^ n.factorization p := by rw [hep, pow_one, add_comm]; exact h121
          exact (mul_dvd_mul hd1 hd2).trans hpair
        have h11_3n : 11 ^ 3 ∣ n := (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3
        have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp h11_3n
        omega
      exact ⟨hleaf61, hno121⟩
    have hnot_19_181 : ¬ (19 ∈ S ∧ 181 ∈ S) := by
      rintro ⟨h19S, h181S⟩
      by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
      · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
        have hsub3 : ({11, 19, 181} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h11_2.1
          · exact h19S
          · exact h181S
        have hto3 : ([11, 19, 181] : List ℕ).toFinset = {11, 19, 181} := by decide
        have h11_19 := refute_Stage1 (by decide) w_b_61_default ok_tab_b_61 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          hS_eMin (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61)
          (fun p hp _ => hno121 p hp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [11, 19, 181] (S \ {11, 19, 181}) 17 tree_tb_181b (by decide)
          (by rw [hto3]; exact Finset.disjoint_sdiff)
          (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
          (fun r hr => by
            obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
            have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
          ok_tree_tb_181b
        rw [if_pos rfl] at h11_19
        have hsub4 : ({11, 17, 19, 181} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h11_2.1
          · exact h11_19.2.1
          · exact h19S
          · exact h181S
        have hto4 : ([11, 17, 19, 181] : List ℕ).toFinset = {11, 17, 19, 181} := by decide
        have hlo23 : ∀ r ∈ S \ {11, 17, 19, 181}, 23 ≤ r := by
          intro r hr
          obtain ⟨hrS, hnot4⟩ := Finset.mem_sdiff.mp hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot4
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
        have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19, 181] : List ℕ) ∨ (0 < 1 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (false = true → r ≠ 103)) := by
          intro r hr
          by_cases hm : r ∈ ([11, 17, 19, 181] : List ℕ)
          · exact Or.inl hm
          · right
            have hrsd : r ∈ S \ {11, 17, 19, 181} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto4, List.mem_toFinset]; exact hm⟩
            exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun h => Bool.noConfusion h⟩
        exact refuteK ok_wt_181b hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          (fun r hr => by rw [eMinK_eq_eMin]; exact hS_eMin r hr)
          (by rw [hto4]; exact hsub4) hsrc (fun p hp hm => hno121 p hp hm)
          (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61)
          (fun h => Bool.noConfusion h) (fun p hp _ => hno121 p hp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [11, 17, 19, 181] (S \ {11, 17, 19, 181}) 23 tk_181b (by decide)
          (by rw [hto4]; exact Finset.disjoint_sdiff)
          (by rw [hto4]; exact Finset.union_sdiff_of_subset hsub4)
          hlo23 ok_tk_181b
      · have hexp11 : ∀ r ∈ S, eMin true false r ≤ n.factorization r := by
          intro r hr
          by_cases hr11 : r = 11
          · subst r
            have hev := hS_even 11 hr (Or.inl (by decide))
            have h2le := (hS_pf 11 hr).2
            have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
            change 4 ≤ n.factorization 11; omega
          · have h1 := hS_eMin r hr
            dsimp only [eMin] at h1 ⊢; simp [hr11] at h1 ⊢; exact h1
        have hsub2 : ({19, 181} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hto2 : ([19, 181] : List ℕ).toFinset = {19, 181} := by decide
        have h11_19 := refute_Stage1 (by decide) w_b_default ok_tab_b hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          hexp11 (fun _ _ => by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [19, 181] (S \ {19, 181}) 11 tree_tb_181a (by decide)
          (by rw [hto2]; exact Finset.disjoint_sdiff)
          (by rw [hto2]; exact Finset.union_sdiff_of_subset hsub2)
          (fun r hr => hS11 r (Finset.mem_sdiff.mp hr).1)
          ok_tree_tb_181a
        rw [if_pos rfl] at h11_19
        have hsub4 : ({11, 17, 19, 181} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h11_19.1
          · exact h11_19.2.1
          · exact h19S
          · exact h181S
        have hto4 : ([11, 17, 19, 181] : List ℕ).toFinset = {11, 17, 19, 181} := by decide
        have hlo23 : ∀ r ∈ S \ {11, 17, 19, 181}, 23 ≤ r := by
          intro r hr
          obtain ⟨hrS, hnot4⟩ := Finset.mem_sdiff.mp hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot4
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
        have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19, 181] : List ℕ) ∨ (0 < 1 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (false = true → r ≠ 103)) := by
          intro r hr
          by_cases hm : r ∈ ([11, 17, 19, 181] : List ℕ)
          · exact Or.inl hm
          · right
            have hrsd : r ∈ S \ {11, 17, 19, 181} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto4, List.mem_toFinset]; exact hm⟩
            exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun h => Bool.noConfusion h⟩
        exact refuteK ok_wt_181a hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          (fun r hr => by rw [eMinK_eq_eMin]; exact hexp11 r hr) (by rw [hto4]; exact hsub4) hsrc (fun _ _ => by simp)
          (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) (fun _ _ _ => by simp)
          (fun r hr (hsk : r ∈ ([13] : List ℕ)) => h13S (List.mem_singleton.mp hsk ▸ hr))
          [11, 17, 19, 181] (S \ {11, 17, 19, 181}) 23 tk_181a (by decide)
          (by rw [hto4]; exact Finset.disjoint_sdiff)
          (by rw [hto4]; exact Finset.union_sdiff_of_subset hsub4)
          hlo23 ok_tk_181a
    have h19_mod4 : 19 ∈ S → n.factorization 19 % 4 = 0 := by
      intro h19S
      have hev := hS_even 19 h19S (Or.inr (by decide))
      by_contra hne0
      have hmod : n.factorization 19 % 4 = 2 := by omega
      have h181pf := hsrc_mod4 h19S hmod (by norm_num : Nat.Prime 181) (by decide) (by decide)
      have h181S : 181 ∈ S := by
        by_contra h181nS
        have h181P : 181 ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨by decide, h181pf⟩, by simp [N, h181nS]⟩
        rcases hban7_P 181 h181P with h | h <;> norm_num at h
      exact hnot_19_181 ⟨h19S, h181S⟩
    have h19_ge4 : 19 ∈ S → 4 ≤ n.factorization 19 := by
      intro h19S
      have h2le := (hS_pf 19 h19S).2
      have hmod := h19_mod4 h19S
      omega
    have hexp19 : ∀ r ∈ S, eMin false true r ≤ n.factorization r := by
      intro r hr
      by_cases hr19 : r = 19
      · subst r; change 4 ≤ n.factorization 19; exact h19_ge4 hr
      · have h1 := hS_eMin r hr
        dsimp only [eMin] at h1 ⊢; simp [hr19] at h1 ⊢; exact h1
    -- Case 3 vs Case 4
    by_cases h103P : 103 ∈ P
    · have h103S : 103 ∉ S := fun h => (Finset.mem_filter.mp h103P).2 (Finset.mem_insert_of_mem h)
      have h13nN : 13 ∉ N := by simp [N, h13S]
      have hban13_P : ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12 := by
        intro p hp
        by_cases h103 : p = 103
        · exact Or.inl h103
        · right; intro hm
          have h13d : 13 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
          exact h103 (hf.2.2.1 13 (by decide) (by decide) h13nN p hp 103 h103P h13d (by decide))
      have hskip4 : ∀ r ∈ S, r ∉ ([13, 103] : List ℕ) := fun r hr hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact h13S hr
        · exact h103S hr
      have hhard : 11 ∈ S ∧ 17 ∈ S ∧ 19 ∈ S ∧
          (S = {11, 17, 19, 29, 79} ∨ S = {11, 17, 19, 41, 53} ∨ S = {11, 17, 19, 79, 97} ∨
           S = {11, 17, 19, 79, 83} ∨ S = {11, 17, 19, 23, 79}) := by
        by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
        · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
          have h11_19 := refute_Stage1 (by decide) w_4_61_default ok_tab_4_61 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
            hexp19 (fun _ _ => by simp) (fun _ => hban7_P) (fun _ => hban13_P) (fun _ => hleaf61)
            (fun p hp _ => hno121 p hp) hskip4
            [11] (S.erase 11) 17 tree_t4b (List.nodup_singleton 11)
            (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
            (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11_2.1)
            (fun r hr => by
              have hrS := Finset.mem_of_mem_erase hr
              have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
              have hne11 := Finset.ne_of_mem_erase hr; have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
              by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
            ok_tree_t4b
          rw [if_pos rfl] at h11_19
          have h61S : 61 ∉ S := fun h => hnot_11_61 ⟨h11_19.1, h⟩
          have h181S : 181 ∉ S := fun h => hnot_19_181 ⟨h11_19.2.2, h⟩
          have hskip4K : ∀ r ∈ S, r ∉ ([13, 61, 103, 181] : List ℕ) := fun r hr hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact h13S hr
            · exact h61S hr
            · exact h103S hr
            · exact h181S hr
          have hsub3 : ({11, 17, 19} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact h11_19.1
            · exact h11_19.2.1
            · exact h11_19.2.2
          have hto3 : ([11, 17, 19] : List ℕ).toFinset = {11, 17, 19} := by decide
          have hlo23 : ∀ r ∈ S \ {11, 17, 19}, 23 ≤ r := by
            intro r hr
            obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
            have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
          have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19] : List ℕ) ∨ (0 < 2 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (true = true → r ≠ 103)) := by
            intro r hr
            by_cases hm : r ∈ ([11, 17, 19] : List ℕ)
            · exact Or.inl hm
            · right
              have hrsd : r ∈ S \ {11, 17, 19} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto3, List.mem_toFinset]; exact hm⟩
              exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun _ h => h103S (h ▸ hr)⟩
          have hc4b := refuteK ok_wt_c4b hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
            (fun r hr => by rw [eMinK_eq_eMin]; exact hexp19 r hr) (by rw [hto3]; exact hsub3) hsrc
            (fun p hp hm => by
              have : p ∈ ([241, 967] : List ℕ) := hm
              exact hno121 p hp this)
            (fun _ => hban7_P) (fun _ => hban13_P) (fun _ => hleaf61) (fun h => Bool.noConfusion h)
            (fun p hp _ => hno121 p hp) hskip4K
            [11, 17, 19] (S \ {11, 17, 19}) 23 tk_c4b (by decide)
            (by rw [hto3]; exact Finset.disjoint_sdiff)
            (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
            hlo23 ok_tk_c4b
          rw [if_pos rfl] at hc4b
          exact ⟨h11_19.1, h11_19.2.1, h11_19.2.2, hc4b⟩
        · have hexp11_19 : ∀ r ∈ S, eMin true true r ≤ n.factorization r := by
            intro r hr
            by_cases hr11 : r = 11
            · subst r
              have hev := hS_even 11 hr (Or.inl (by decide))
              have h2le := (hS_pf 11 hr).2
              have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
              change 4 ≤ n.factorization 11; omega
            · have h1 := hexp19 r hr
              dsimp only [eMin] at h1 ⊢; simp [hr11] at h1 ⊢; exact h1
          have h11_19 := refute_Stage1 (by decide) w_4_default ok_tab_4 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
            hexp11_19 (fun _ _ => by simp) (fun _ => hban7_P) (fun _ => hban13_P) (fun h => Bool.noConfusion h)
            (fun _ _ _ => by simp) hskip4
            [] S 11 tree_t4a List.nodup_nil
            (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
            (by rw [List.toFinset_nil, Finset.empty_union])
            (fun r hr => hS11 r hr) ok_tree_t4a
          rw [if_pos rfl] at h11_19
          have h61S : 61 ∉ S := fun h => hnot_11_61 ⟨h11_19.1, h⟩
          have h181S : 181 ∉ S := fun h => hnot_19_181 ⟨h11_19.2.2, h⟩
          have hskip4K : ∀ r ∈ S, r ∉ ([13, 61, 103, 181] : List ℕ) := fun r hr hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact h13S hr
            · exact h61S hr
            · exact h103S hr
            · exact h181S hr
          have hsub3 : ({11, 17, 19} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact h11_19.1
            · exact h11_19.2.1
            · exact h11_19.2.2
          have hto3 : ([11, 17, 19] : List ℕ).toFinset = {11, 17, 19} := by decide
          have hlo23 : ∀ r ∈ S \ {11, 17, 19}, 23 ≤ r := by
            intro r hr
            obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
            have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
            have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
          have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19] : List ℕ) ∨ (0 < 2 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (true = true → r ≠ 103)) := by
            intro r hr
            by_cases hm : r ∈ ([11, 17, 19] : List ℕ)
            · exact Or.inl hm
            · right
              have hrsd : r ∈ S \ {11, 17, 19} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto3, List.mem_toFinset]; exact hm⟩
              exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun _ h => h103S (h ▸ hr)⟩
          have hc4a := refuteK ok_wt_c4a hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
            (fun r hr => by rw [eMinK_eq_eMin]; exact hexp11_19 r hr)
            (by rw [hto3]; exact hsub3) hsrc (fun _ _ => by simp)
            (fun _ => hban7_P) (fun _ => hban13_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
            (fun _ _ _ => by simp) hskip4K
            [11, 17, 19] (S \ {11, 17, 19}) 23 tk_c4a (by decide)
            (by rw [hto3]; exact Finset.disjoint_sdiff)
            (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
            hlo23 ok_tk_c4a
          rw [if_pos rfl] at hc4a
          exact ⟨h11_19.1, h11_19.2.1, h11_19.2.2, hc4a⟩
      obtain ⟨h11S, h17S, h19S, hS5⟩ := hhard
      have hsrc_odd : ∀ {q k r : ℕ}, q ∈ S → n.factorization q % (2 * k) = k →
          r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ n.primeFactors := by
        intro q k r hqS hmod hr hr2 hrd
        have hqpf := (hS_pf q hqS).1
        have hqd := one_add_pow_dvd_of_odd_mul (z := q) hmod
        have hr2n : r ∣ 2 * n :=
          (hrd.trans hqd).trans (hprod ▸ Finset.dvd_prod_of_mem _ hqpf)
        have hcop : Nat.Coprime r 2 :=
          hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
        exact Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left hr2n, hn0⟩
      have hS_lt100 : ∀ r ∈ S, r < 100 := by
        intro r hr
        rcases hS5 with h | h | h | h | h <;> rw [h] at hr <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr <;> omega
      have he17_8 : 8 ≤ n.factorization 17 := by
        have hev := hS_even 17 h17S (Or.inl (by decide))
        have h17pf := (hS_pf 17 h17S).1
        have h2le := (hS_pf 17 h17S).2
        have h4 : n.factorization 17 % 4 = 0 := by
          by_contra hne0
          have hmod : n.factorization 17 % (2 * 2) = 2 := by omega
          exact hnot5 17 h17pf ((by decide : 5 ∣ 1 + 17 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 17) hmod))
        by_contra hlt
        have hmod : n.factorization 17 % (2 * 4) = 4 := by omega
        have hp : Nat.Prime 41761 := by norm_num
        have hpf := hsrc_odd h17S hmod hp (by decide) (by decide)
        have hnS : 41761 ∉ S := fun h => by have := hS_lt100 41761 h; omega
        have hP : 41761 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hpf⟩, by simp [N, hnS]⟩
        rcases hban7_P 41761 hP with h | h <;> norm_num at h
      have he19_8 : 8 ≤ n.factorization 19 := by
        have h19m := h19_mod4 h19S
        have h19_4 := h19_ge4 h19S
        by_contra hlt
        have hmod : n.factorization 19 % (2 * 4) = 4 := by omega
        have hp : Nat.Prime 3833 := by norm_num
        have hpf := hsrc_odd h19S hmod hp (by decide) (by decide)
        have hnN : 3833 ∉ N := fun h => by
          simp only [N, Finset.mem_insert] at h
          rcases h with h3' | hS'
          · omega
          · have := hS_lt100 3833 hS'; omega
        exact hsimp 3833 hpf (by decide) (simp_exp 3833 hpf (by decide) hnN) (by decide)
      have he79_4 : 79 ∈ S → 4 ≤ n.factorization 79 := by
        intro h79S
        have hev := hS_even 79 h79S (Or.inr (by decide))
        have h2le := (hS_pf 79 h79S).2
        by_contra hlt
        have hmod : n.factorization 79 % (2 * 2) = 2 := by omega
        have hp : Nat.Prime 3121 := by norm_num
        have hpf := hsrc_odd h79S hmod hp (by decide) (by decide)
        have hnS : 3121 ∉ S := fun h => by have := hS_lt100 3121 h; omega
        have hP : 3121 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hpf⟩, by simp [N, hnS]⟩
        rcases hban7_P 3121 hP with h | h <;> norm_num at h
      have he11_6 : n.factorization 11 ≠ 2 → 6 ≤ n.factorization 11 := by
        intro hne2
        have hev := hS_even 11 h11S (Or.inl (by decide))
        have h2le := (hS_pf 11 h11S).2
        by_contra hlt
        have h4 : n.factorization 11 = 4 := by omega
        have hmod : n.factorization 11 % (2 * 4) = 4 := by rw [h4]
        have hp : Nat.Prime 7321 := by norm_num
        have hpf := hsrc_odd h11S hmod hp (by decide) (by decide)
        have hnS : 7321 ∉ S := fun h => by have := hS_lt100 7321 h; omega
        have hP : 7321 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hpf⟩, by simp [N, hnS]⟩
        rcases hban7_P 7321 hP with h | h <;> norm_num at h
      have hban11_of : n.factorization 11 = 2 → 373 ∈ P →
          ∀ p ∈ P, p = 43 ∨ p = 373 ∨ (p + 1) % 11 ≠ 0 := by
        intro he11 h373P p hpP
        by_cases hp43 : p = 43; · exact Or.inl hp43
        by_cases hp373 : p = 373; · exact Or.inr (Or.inl hp373)
        right; right; intro hm
        have h43P := h43_of_11 h11S
        have h43pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
        have h373pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h373P).1
        have hppf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1
        have he43 : n.factorization 43 = 1 := simp_exp 43 h43pf (by decide) (Finset.mem_filter.mp h43P).2
        have he373 : n.factorization 373 = 1 := simp_exp 373 h373pf (by decide) (Finset.mem_filter.mp h373P).2
        have hep : n.factorization p = 1 := simp_exp p hppf (hP_prime p hpP).2 (Finset.mem_filter.mp hpP).2
        have htriple : (1 + 43 ^ n.factorization 43) * (1 + 373 ^ n.factorization 373) *
            (1 + p ^ n.factorization p) ∣ 2 * n := by
          rw [← hprod, ← Finset.mul_prod_erase _ _ h43pf,
              ← Finset.mul_prod_erase (n.primeFactors.erase 43) _ (Finset.mem_erase.mpr ⟨by decide, h373pf⟩),
              ← Finset.mul_prod_erase ((n.primeFactors.erase 43).erase 373) _
                (Finset.mem_erase.mpr ⟨hp373, Finset.mem_erase.mpr ⟨hp43, hppf⟩⟩)]
          simp only [← mul_assoc]
          exact dvd_mul_right _ _
        have hd1 : 11 ∣ 1 + 43 ^ n.factorization 43 := by rw [he43]; decide
        have hd2 : 11 ∣ 1 + 373 ^ n.factorization 373 := by rw [he373]; decide
        have hd3 : 11 ∣ 1 + p ^ n.factorization p := by
          rw [hep, pow_one, add_comm, Nat.dvd_iff_mod_eq_zero]; exact hm
        have h11_3 : 11 ^ 3 ∣ 2 * n := by
          rw [show (11 ^ 3 : ℕ) = 11 * 11 * 11 by decide]
          exact (mul_dvd_mul (mul_dvd_mul hd1 hd2) hd3).trans htriple
        have h11_3n : 11 ^ 3 ∣ n := (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3
        have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp h11_3n
        omega
      have discharge5 : ∀ {S_list : List ℕ} {h79 : Bool}
          {w_hi w_no w_in : WTree} {em_hi em_no em_in : List (ℕ × ℕ)},
          S_list.Nodup → S_list.toFinset = S → (h79 = true → 79 ∈ S) →
          checkWTreeK S_list [] 0 1000 true true false false w_hi w_hi = true →
          checkLeaf5 S_list [] true true false false w_hi.lookup [] false true true false true h79 S_list em_hi = true →
          checkWTreeK S_list [241, 373, 967] 0 1000 true true true false w_no w_no = true →
          checkLeaf5 S_list [241, 373, 967] true true true false w_no.lookup [241, 967] false false true false true h79 S_list em_no = true →
          checkWTreeK S_list [241, 967] 0 1000 true true true true w_in w_in = true →
          checkLeaf5 S_list [241, 967] true true true true w_in.lookup [241, 967] false false true false true h79 S_list em_in = true →
          False := by
        intro S_list h79 w_hi w_no w_in em_hi em_no em_in hnd hSeq h79_ok
          ok_w_hi ok_l_hi ok_w_no ok_l_no ok_w_in ok_l_in
        have hexp5 : ∀ (b11 : Bool), (b11 = true → 6 ≤ n.factorization 11) →
            ∀ r ∈ S, eMinK false b11 true false true h79 r ≤ n.factorization r := by
          intro b11 hb11 r hr
          dsimp only [eMinK]
          by_cases h11 : r = 11
          · subst r
            cases b11
            · simp [(hS_pf 11 hr).2]
            · simp [hb11 rfl]
          · by_cases h17 : r = 17
            · subst r; simp [he17_8]
            · by_cases h19 : r = 19
              · subst r; simp [he19_8]
              · by_cases h79r : r = 79
                · subst r
                  cases h79_eq : h79
                  · simp [(hS_pf 79 hr).2]
                  · simp [he79_4 (h79_ok h79_eq)]
                · have h1 := hS_eMin r hr
                  dsimp only [eMin] at h1
                  simp [h11, h17, h19, h79r] at h1 ⊢
                  exact h1
        by_cases he11 : n.factorization 11 = 2
        · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11S he11
          by_cases h373 : 373 ∈ P
          · exact refute5 ok_w_in ok_l_in hn h3 hn5 ha23 hsimp hS hS7 hcard
              (hexp5 false (fun h => Bool.noConfusion h)) hnd hSeq
              (fun p hp hm => hno121 p hp hm)
              (fun _ => hban7_P) (fun _ => hban13_P) (fun _ => hleaf61)
              (fun _ => hban11_of he11 h373) (fun p hp _ => hno121 p hp)
          · exact refute5 ok_w_no ok_l_no hn h3 hn5 ha23 hsimp hS hS7 hcard
              (hexp5 false (fun h => Bool.noConfusion h)) hnd hSeq
              (fun p hp hm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · exact hno121 241 hp (by simp)
                · exact h373 hp
                · exact hno121 967 hp (by simp))
              (fun _ => hban7_P) (fun _ => hban13_P) (fun _ => hleaf61)
              (fun h => Bool.noConfusion h) (fun p hp _ => hno121 p hp)
        · exact refute5 ok_w_hi ok_l_hi hn h3 hn5 ha23 hsimp hS hS7 hcard
            (hexp5 true (fun _ => he11_6 he11)) hnd hSeq
            (fun _ _ => by simp) (fun _ => hban7_P) (fun _ => hban13_P)
            (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun _ _ _ => by simp)
      rcases hS5 with hEq | hEq | hEq | hEq | hEq
      · exact discharge5 (by decide) (by rw [hEq]; decide) (fun _ => by rw [hEq]; simp)
          ok_w_e5_29_79_hi ok_l_e5_29_79_hi ok_w_e5_29_79_no373 ok_l_e5_29_79_no373 ok_w_e5_29_79_in373 ok_l_e5_29_79_in373
      · exact discharge5 (by decide) (by rw [hEq]; decide) (fun h => Bool.noConfusion h)
          ok_w_e5_41_53_hi ok_l_e5_41_53_hi ok_w_e5_41_53_no373 ok_l_e5_41_53_no373 ok_w_e5_41_53_in373 ok_l_e5_41_53_in373
      · exact discharge5 (by decide) (by rw [hEq]; decide) (fun _ => by rw [hEq]; simp)
          ok_w_e5_79_97_hi ok_l_e5_79_97_hi ok_w_e5_79_97_no373 ok_l_e5_79_97_no373 ok_w_e5_79_97_in373 ok_l_e5_79_97_in373
      · exact discharge5 (by decide) (by rw [hEq]; decide) (fun _ => by rw [hEq]; simp)
          ok_w_e5_79_83_hi ok_l_e5_79_83_hi ok_w_e5_79_83_no373 ok_l_e5_79_83_no373 ok_w_e5_79_83_in373 ok_l_e5_79_83_in373
      · exact discharge5 (by decide) (by rw [hEq]; decide) (fun _ => by rw [hEq]; simp)
          ok_w_e5_23_79_hi ok_l_e5_23_79_hi ok_w_e5_23_79_no373 ok_l_e5_23_79_no373 ok_w_e5_23_79_in373 ok_l_e5_23_79_in373
    · -- Case 3: 103 ∉ P
      have h103nP : ∀ p ∈ P, p ∉ ([103] : List ℕ) := fun p hp hm =>
        h103P (List.mem_singleton.mp hm ▸ hp)
      have hskip3 : ∀ r ∈ S, r ∉ ([13] : List ℕ) := fun r hr hm =>
        h13S (List.mem_singleton.mp hm ▸ hr)
      by_cases h11_2 : 11 ∈ S ∧ n.factorization 11 = 2
      · obtain ⟨hleaf61, hno121⟩ := h11_eq2_facts h11_2.1 h11_2.2
        have h11_19 := refute_Stage1 (by decide) w_3_61_default ok_tab_3_61 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          hexp19 (fun p hp hm => h103nP p hp hm) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61)
          (fun p hp _ hm => hno121 p hp hm) hskip3
          [11] (S.erase 11) 17 tree_t3b (List.nodup_singleton 11)
          (by rw [List.toFinset_cons, List.toFinset_nil]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase 11 S, Finset.disjoint_empty_left _⟩)
          (by rw [List.toFinset_cons, List.toFinset_nil, Finset.insert_union, Finset.empty_union]; exact Finset.insert_erase h11_2.1)
          (fun r hr => by
            have hrS := Finset.mem_of_mem_erase hr
            have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
            have hne11 := Finset.ne_of_mem_erase hr; have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
            by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr)
          ok_tree_t3b
        rw [if_pos rfl] at h11_19
        have h61S : 61 ∉ S := fun h => hnot_11_61 ⟨h11_19.1, h⟩
        have h181S : 181 ∉ S := fun h => hnot_19_181 ⟨h11_19.2.2, h⟩
        have hskip3K : ∀ r ∈ S, r ∉ ([13, 61, 181] : List ℕ) := fun r hr hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact h13S hr
          · exact h61S hr
          · exact h181S hr
        have hsub3 : ({11, 17, 19} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h11_19.1
          · exact h11_19.2.1
          · exact h11_19.2.2
        have hto3 : ([11, 17, 19] : List ℕ).toFinset = {11, 17, 19} := by decide
        have hlo23 : ∀ r ∈ S \ {11, 17, 19}, 23 ≤ r := by
          intro r hr
          obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
        have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19] : List ℕ) ∨ (0 < 2 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (false = true → r ≠ 103)) := by
          intro r hr
          by_cases hm : r ∈ ([11, 17, 19] : List ℕ)
          · exact Or.inl hm
          · right
            have hrsd : r ∈ S \ {11, 17, 19} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto3, List.mem_toFinset]; exact hm⟩
            exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun h => Bool.noConfusion h⟩
        have hforb3K : ∀ p ∈ P, p ∉ ([103, 241, 967] : List ℕ) := fun p hp hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact h103P hp
          · exact hno121 241 hp (by simp)
          · exact hno121 967 hp (by simp)
        exact refuteK ok_wt_c3b hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          (fun r hr => by rw [eMinK_eq_eMin]; exact hexp19 r hr)
          (by rw [hto3]; exact hsub3) hsrc hforb3K
          (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun _ => hleaf61) (fun h => Bool.noConfusion h)
          (fun p hp _ => hno121 p hp) hskip3K
          [11, 17, 19] (S \ {11, 17, 19}) 23 tk_c3b (by decide)
          (by rw [hto3]; exact Finset.disjoint_sdiff)
          (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
          hlo23 ok_tk_c3b
      · have hexp11_19 : ∀ r ∈ S, eMin true true r ≤ n.factorization r := by
          intro r hr
          by_cases hr11 : r = 11
          · subst r
            have hev := hS_even 11 hr (Or.inl (by decide))
            have h2le := (hS_pf 11 hr).2
            have hne2 : n.factorization 11 ≠ 2 := fun h => h11_2 ⟨hr, h⟩
            change 4 ≤ n.factorization 11; omega
          · have h1 := hexp19 r hr
            dsimp only [eMin] at h1 ⊢; simp [hr11] at h1 ⊢; exact h1
        have h11_19 := refute_Stage1 (by decide) w_3_default ok_tab_3 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          hexp11_19 (fun p hp hm => h103nP p hp hm) (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp) hskip3
          [] S 11 tree_t3a List.nodup_nil
          (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
          (by rw [List.toFinset_nil, Finset.empty_union])
          (fun r hr => hS11 r hr) ok_tree_t3a
        rw [if_pos rfl] at h11_19
        have h61S : 61 ∉ S := fun h => hnot_11_61 ⟨h11_19.1, h⟩
        have h181S : 181 ∉ S := fun h => hnot_19_181 ⟨h11_19.2.2, h⟩
        have hskip3K : ∀ r ∈ S, r ∉ ([13, 61, 181] : List ℕ) := fun r hr hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact h13S hr
          · exact h61S hr
          · exact h181S hr
        have hsub3 : ({11, 17, 19} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h11_19.1
          · exact h11_19.2.1
          · exact h11_19.2.2
        have hto3 : ([11, 17, 19] : List ℕ).toFinset = {11, 17, 19} := by decide
        have hlo23 : ∀ r ∈ S \ {11, 17, 19}, 23 ≤ r := by
          intro r hr
          obtain ⟨hrS, hnot3⟩ := Finset.mem_sdiff.mp hr
          have h11 := hS11 r hrS; have hpr := (hS7 r hrS).1
          have hne13 : r ≠ 13 := fun h => h13S (h ▸ hrS)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
          by_contra hlt; interval_cases r <;> first | omega | norm_num at hpr
        have hsrc : ∀ r ∈ S, r ∈ ([11, 17, 19] : List ℕ) ∨ (0 < 2 ∧ 23 ≤ r ∧ r ≠ 13 ∧ (false = true → r ≠ 103)) := by
          intro r hr
          by_cases hm : r ∈ ([11, 17, 19] : List ℕ)
          · exact Or.inl hm
          · right
            have hrsd : r ∈ S \ {11, 17, 19} := Finset.mem_sdiff.mpr ⟨hr, by rw [← hto3, List.mem_toFinset]; exact hm⟩
            exact ⟨by omega, hlo23 r hrsd, fun h => h13S (h ▸ hr), fun h => Bool.noConfusion h⟩
        exact refuteK ok_wt_c3a hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
          (fun r hr => by rw [eMinK_eq_eMin]; exact hexp11_19 r hr)
          (by rw [hto3]; exact hsub3) hsrc (fun p hp hm => h103nP p hp hm)
          (fun _ => hban7_P) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
          (fun _ _ _ => by simp) hskip3K
          [11, 17, 19] (S \ {11, 17, 19}) 23 tk_c3a (by decide)
          (by rw [hto3]; exact Finset.disjoint_sdiff)
          (by rw [hto3]; exact Finset.union_sdiff_of_subset hsub3)
          hlo23 ok_tk_c3a
  · -- Case 2 else: 13 ∉ P
    have h13nP : ∀ p ∈ P, p ∉ ([13] : List ℕ) := fun p hp hm =>
      h13P (List.mem_singleton.mp hm ▸ hp)
    exact refute_Stage1 (by decide) w_2_default ok_tab_2 hn h3 hn5 ha23 hsimp hS hS7 hcard hnt
      hS_eMin h13nP (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun _ _ _ => by simp) (fun _ _ => by simp)
      [] S 11 tree_t2 List.nodup_nil
      (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_left S)
      (by rw [List.toFinset_nil, Finset.empty_union])
      (fun r hr => hS11 r hr) ok_tree_t2

end NoFiveClassify

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 :=
  NoFiveClassify.classify_five
