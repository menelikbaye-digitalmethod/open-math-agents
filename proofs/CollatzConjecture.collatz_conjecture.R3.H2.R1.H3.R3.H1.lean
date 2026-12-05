import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H1 (Three-Fifths Power-Law Predecessor Bound)
-- Credit: @Twalways

/-!
# Three-Fifths Power-Law Predecessor Growth (`X^3 <= 1607578125000 * b^3 * P_b(X)^5`)

Extending the suffix-free inverse Syracuse branching engine to `mod 243` (`depth 4`, `57` words,
`162` eigen-weights), we prove unconditionally for every `b` with `b % 6 = 5` and every `X > b`
that `X ^ 3 <= 1607578125000 * b ^ 3 * (#{m < X | m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t, collatzStep^[t] m = b}) ^ 5`.
-/

open CollatzConjecture

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

private lemma oddPart_of_odd {x : ℕ} (hx : x % 2 = 1) : oddPart x = x := by
  cases x with
  | zero => omega
  | succ k =>
    conv_lhs => unfold oddPart
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma v2_of_odd {x : ℕ} (hx : x % 2 = 1) : v2 x = 0 := by
  cases x with
  | zero => omega
  | succ k =>
    conv_lhs => unfold v2
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma oddPart_two_mul {m : ℕ} (hm : 0 < m) : oddPart (2 * m) = oddPart m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold oddPart
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma v2_two_mul {m : ℕ} (hm : 0 < m) : v2 (2 * m) = 1 + v2 m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold v2
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma oddPart_two_pow_mul : ∀ k x : ℕ, x % 2 = 1 → oddPart (2 ^ k * x) = x
  | 0, x, hx => by simpa using oddPart_of_odd hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, oddPart_two_mul hpos]
    exact oddPart_two_pow_mul k x hx

private lemma v2_two_pow_mul : ∀ k x : ℕ, x % 2 = 1 → v2 (2 ^ k * x) = k
  | 0, x, hx => by simpa using v2_of_odd hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, v2_two_mul hpos, v2_two_pow_mul k x hx]
    omega

private def syr (y : ℕ) : ℕ := oddPart (3 * y + 1)
private def syrExp (y : ℕ) : ℕ := v2 (3 * y + 1)

private def syrExpList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => syrExp z :: syrExpList k (syr z)

private lemma syrExpList_add (a b z : ℕ) :
    syrExpList (a + b) z = syrExpList a z ++ syrExpList b (syr^[a] z) := by
  induction a generalizing z with
  | zero => simp [syrExpList]
  | succ a ih =>
    rw [Nat.succ_add, syrExpList, syrExpList, List.cons_append, ih (syr z), Function.iterate_succ_apply]

private lemma collatz_even_pow : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hstep : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [hstep]
    exact collatz_even_pow e x

private lemma collatz_odd_reach {c x e : ℕ} (hc : c % 2 = 1) (h3 : 3 * c + 1 = 2 ^ e * x) :
    ∃ t : ℕ, collatzStep^[t] c = x := by
  refine ⟨e + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have ho : ¬ Even c := by rw [Nat.even_iff]; omega
  have hstep : collatzStep c = 2 ^ e * x := by
    simp only [collatzStep, if_neg ho, h3]
  rw [hstep]
  exact collatz_even_pow e x

private def stepInv (e x : ℕ) : ℕ := (2 ^ e * x - 1) / 3

private def applyWord : List ℕ → ℕ → ℕ
  | [], x => x
  | e :: es, x => applyWord es (stepInv e x)

private def allWords : List (List ℕ) :=
  [[4, 1, 1, 1], [5, 1, 1, 1], [6, 1, 1, 1], [7, 1, 1, 1], [8, 1, 1, 1], [9, 1, 1, 1],
   [10, 1, 1, 1], [3, 2, 1, 1], [4, 2, 1, 1], [5, 2, 1, 1], [6, 2, 1, 1], [7, 2, 1, 1],
   [8, 2, 1, 1], [9, 2, 1, 1], [10, 2, 1, 1], [3, 1, 1], [4, 1, 1], [5, 1, 1],
   [6, 1, 1], [7, 1, 1], [8, 1, 1], [9, 1, 1], [10, 1, 1], [3, 1, 2, 1],
   [4, 1, 2, 1], [5, 1, 2, 1], [6, 1, 2, 1], [7, 1, 2, 1], [8, 1, 2, 1], [9, 1, 2, 1],
   [10, 1, 2, 1], [2, 2, 1], [3, 2, 1], [4, 2, 1], [5, 2, 1], [6, 2, 1],
   [7, 2, 1], [8, 2, 1], [9, 2, 1], [10, 2, 1], [3, 1], [4, 1],
   [5, 1], [6, 1], [7, 1], [8, 1], [9, 1], [10, 1],
   [2], [3], [4], [5], [6], [7],
   [8], [9], [10]]

private def weight (r : ℕ) : ℕ :=
  match r % 243 with
  | 1 => 79
  | 2 => 34
  | 4 => 51
  | 5 => 62
  | 7 => 34
  | 8 => 22
  | 10 => 75
  | 11 => 56
  | 13 => 23
  | 14 => 52
  | 16 => 35
  | 17 => 15
  | 19 => 49
  | 20 => 53
  | 22 => 34
  | 23 => 44
  | 25 => 27
  | 26 => 16
  | 28 => 81
  | 29 => 31
  | 31 => 53
  | 32 => 53
  | 34 => 25
  | 35 => 22
  | 37 => 83
  | 38 => 49
  | 40 => 20
  | 41 => 49
  | 43 => 39
  | 44 => 20
  | 46 => 68
  | 47 => 77
  | 49 => 49
  | 50 => 41
  | 52 => 26
  | 53 => 17
  | 55 => 63
  | 56 => 29
  | 58 => 48
  | 59 => 49
  | 61 => 33
  | 62 => 27
  | 64 => 83
  | 65 => 53
  | 67 => 26
  | 68 => 38
  | 70 => 35
  | 71 => 20
  | 73 => 57
  | 74 => 40
  | 76 => 40
  | 77 => 38
  | 79 => 24
  | 80 => 16
  | 82 => 77
  | 83 => 34
  | 85 => 50
  | 86 => 59
  | 88 => 32
  | 89 => 18
  | 91 => 58
  | 92 => 67
  | 94 => 26
  | 95 => 44
  | 97 => 36
  | 98 => 16
  | 100 => 63
  | 101 => 47
  | 103 => 35
  | 104 => 39
  | 106 => 27
  | 107 => 16
  | 109 => 78
  | 110 => 26
  | 112 => 43
  | 113 => 44
  | 115 => 29
  | 116 => 27
  | 118 => 77
  | 119 => 67
  | 121 => 22
  | 122 => 50
  | 124 => 41
  | 125 => 22
  | 127 => 60
  | 128 => 65
  | 130 => 54
  | 131 => 32
  | 133 => 29
  | 134 => 17
  | 136 => 60
  | 137 => 35
  | 139 => 46
  | 140 => 53
  | 142 => 32
  | 143 => 25
  | 145 => 85
  | 146 => 52
  | 148 => 28
  | 149 => 40
  | 151 => 33
  | 152 => 21
  | 154 => 59
  | 155 => 46
  | 157 => 59
  | 158 => 37
  | 160 => 25
  | 161 => 15
  | 163 => 71
  | 164 => 33
  | 166 => 52
  | 167 => 46
  | 169 => 29
  | 170 => 23
  | 172 => 92
  | 173 => 62
  | 175 => 25
  | 176 => 49
  | 178 => 29
  | 179 => 18
  | 181 => 63
  | 182 => 33
  | 184 => 41
  | 185 => 39
  | 187 => 21
  | 188 => 18
  | 190 => 70
  | 191 => 30
  | 193 => 52
  | 194 => 54
  | 196 => 26
  | 197 => 21
  | 199 => 100
  | 200 => 65
  | 202 => 22
  | 203 => 45
  | 205 => 30
  | 206 => 18
  | 208 => 61
  | 209 => 57
  | 211 => 51
  | 212 => 41
  | 214 => 26
  | 215 => 12
  | 217 => 68
  | 218 => 34
  | 220 => 39
  | 221 => 64
  | 223 => 30
  | 224 => 19
  | 226 => 69
  | 227 => 48
  | 229 => 24
  | 230 => 44
  | 232 => 42
  | 233 => 19
  | 235 => 58
  | 236 => 41
  | 238 => 44
  | 239 => 37
  | 241 => 25
  | 242 => 15
  | _ => 0

private def applyMod : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], m, v => if 3 ≤ m ∧ v % 3 ≠ 0 then some (m, v) else none
  | e :: es, m, v =>
      if 3 ≤ m ∧ 1 ≤ e ∧ (2 ^ e * v) % 3 = 1 then
        let m' := m / 3
        let v' := ((2 ^ e * v - 1) / 3) % m'
        applyMod es m' v'
      else none

private def minLiftWeight (m' v' : ℕ) : ℕ :=
  (List.range (243 / m')).foldl (fun acc j => min acc (weight (v' + j * m'))) 100

private def qCoeff (w : List ℕ) : ℕ :=
  match w.length, w.sum with
  | 1, 2 => 841
  | 1, 3 => 555
  | 1, 4 => 366
  | 1, 5 => 241
  | 1, 6 => 159
  | 1, 7 => 105
  | 1, 8 => 69
  | 1, 9 => 45
  | 1, 10 => 30
  | 2, 4 => 708
  | 2, 5 => 467
  | 2, 6 => 308
  | 2, 7 => 203
  | 2, 8 => 134
  | 2, 9 => 88
  | 2, 10 => 58
  | 2, 11 => 38
  | 3, 5 => 903
  | 3, 6 => 595
  | 3, 7 => 393
  | 3, 8 => 259
  | 3, 9 => 171
  | 3, 10 => 112
  | 3, 11 => 74
  | 3, 12 => 49
  | 3, 13 => 32
  | 4, 7 => 759
  | 4, 8 => 501
  | 4, 9 => 330
  | 4, 10 => 218
  | 4, 11 => 143
  | 4, 12 => 94
  | 4, 13 => 62
  | 4, 14 => 41
  | _, _ => 0

private def validWords (r : ℕ) : List (List ℕ) :=
  allWords.filter (fun w => (applyMod w 243 r).isSome)

private def rhsTerm (r : ℕ) (w : List ℕ) : ℕ :=
  match applyMod w 243 r with
  | some (m', v') => qCoeff w * minLiftWeight m' v'
  | none => 0

private def rhsSum (r : ℕ) : ℕ :=
  (validWords r).foldl (fun acc w => acc + rhsTerm r w) 0

private lemma qCoeff_pow5_le :
    ∀ w ∈ allWords, (qCoeff w) ^ 5 * (2 ^ w.sum) ^ 3 ≤ 1000 ^ 5 * (3 ^ w.length) ^ 3 := by
  decide +kernel

private lemma weight_bounds :
    ∀ r : Fin 243, r.val % 3 ≠ 0 → 12 ≤ weight r.val ∧ weight r.val ≤ 100 := by
  decide +kernel

private lemma weight_le_100 : ∀ r : Fin 243, weight r.val ≤ 100 := by
  decide +kernel

private lemma allWords_nodup : allWords.Nodup := by
  decide +kernel

private lemma allWords_len_le4 : ∀ w ∈ allWords, w.length ≤ 4 := by
  decide +kernel

private lemma allWords_scale_lt :
    ∀ w ∈ allWords, 2 ^ w.sum < 342 * 3 ^ w.length := by
  decide +kernel

private lemma cert_ok :
    ∀ r : Fin 243, r.val % 3 ≠ 0 → 1000 * weight r.val ≤ rhsSum r.val := by
  decide +kernel

private def parentLen (z : ℕ) : ℕ :=
  let e1 := syrExp z
  if 2 ≤ e1 then 1
  else
    let z1 := syr z
    let e2 := syrExp z1
    if 3 ≤ e2 then 2
    else
      let e3 := syrExp (syr z1)
      if (e2 = 2 ∧ 2 ≤ e3) ∨ (e2 = 1 ∧ 3 ≤ e3) then 3
      else 4

private def parent (z : ℕ) : ℕ := syr^[parentLen z] z

private lemma foldl_min_le_init (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc j => min acc (f j)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init (f a))) (min_le_left _ _)

private lemma foldl_min_le_mem (l : List ℕ) (f : ℕ → ℕ) (init x : ℕ) (hx : x ∈ l) :
    l.foldl (fun acc j => min acc (f j)) init ≤ f x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (foldl_min_le_init t f (min init (f x))) (min_le_right _ _)
    · exact ih (min init (f a)) ht

private lemma minLiftWeight_le {m' v' y : ℕ} (hdvd : m' ∣ 243) (hmod : y % m' = v') :
    minLiftWeight m' v' ≤ weight (y % 243) := by
  have h243 : y % 243 % m' = v' := by
    rw [Nat.mod_mod_of_dvd y hdvd, hmod]
  have hlt243 : y % 243 < 243 := Nat.mod_lt y (by decide)
  have hmul : 243 = m' * (243 / m') := (Nat.mul_div_cancel' hdvd).symm
  have hdm : m' * ((y % 243) / m') + (y % 243) % m' = y % 243 := Nat.div_add_mod (y % 243) m'
  have hj_lt : (y % 243) / m' < 243 / m' := by
    by_contra hge
    have hmul_le : m' * (243 / m') ≤ m' * ((y % 243) / m') := Nat.mul_le_mul_left m' (by omega)
    omega
  have hy_eq : y % 243 = v' + ((y % 243) / m') * m' := by
    rw [h243] at hdm
    have hcomm : m' * ((y % 243) / m') = ((y % 243) / m') * m' := mul_comm _ _
    omega
  have hmem : (y % 243) / m' ∈ List.range (243 / m') := List.mem_range.mpr hj_lt
  have hle := foldl_min_le_mem (List.range (243 / m')) (fun k => weight (v' + k * m')) 100 ((y % 243) / m') hmem
  rw [← hy_eq] at hle
  exact hle

private lemma stepInv_spec {e m x : ℕ} (hm3 : 3 ∣ m) (he : 1 ≤ e)
    (hx_ge : 2 ≤ x) (hmod : (2 ^ e * (x % m)) % 3 = 1) :
    3 * stepInv e x + 1 = 2 ^ e * x ∧
    stepInv e x % 2 = 1 ∧
    1 ≤ stepInv e x ∧
    stepInv e x % (m / 3) = ((2 ^ e * (x % m) - 1) / 3) % (m / 3) := by
  have h3x : (2 ^ e * x) % 3 = 1 := by
    have hxm : x % 3 = (x % m) % 3 := (Nat.mod_mod_of_dvd x hm3).symm
    calc (2 ^ e * x) % 3 = ((2 ^ e % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ _
      _ = ((2 ^ e % 3) * ((x % m) % 3)) % 3 := by rw [hxm]
      _ = (2 ^ e * (x % m)) % 3 := (Nat.mul_mod _ _ _).symm
      _ = 1 := hmod
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have h2ex : 4 ≤ 2 ^ e * x := by nlinarith only [h2e, hx_ge]
  have heq : 3 * stepInv e x + 1 = 2 ^ e * x := by
    unfold stepInv
    omega
  have h2even : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hodd : stepInv e x % 2 = 1 := by
    obtain ⟨t, ht⟩ := h2even
    rw [ht, mul_assoc] at heq
    omega
  have hge1 : 1 ≤ stepInv e x := by omega
  have hcong : stepInv e x % (m / 3) = ((2 ^ e * (x % m) - 1) / 3) % (m / 3) := by
    have hxm_pos : 1 ≤ x % m := by
      by_contra h0
      have hz : x % m = 0 := by omega
      rw [hz, mul_zero] at hmod
      omega
    have h2ev : 2 ≤ 2 ^ e * (x % m) := by nlinarith only [h2e, hxm_pos]
    have hdiv_v : 3 * ((2 ^ e * (x % m) - 1) / 3) + 1 = 2 ^ e * (x % m) := by omega
    have hdm : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hm_eq : 3 * (m / 3) = m := Nat.mul_div_cancel' hm3
    have hdiff : stepInv e x = (2 ^ e * (x % m) - 1) / 3 + (m / 3) * (2 ^ e * (x / m)) := by
      have h3eq : 3 * stepInv e x =
          3 * ((2 ^ e * (x % m) - 1) / 3 + (m / 3) * (2 ^ e * (x / m))) := by
        have h1 : 2 ^ e * x = 2 ^ e * (x % m) + 3 * ((m / 3) * (2 ^ e * (x / m))) := by
          calc 2 ^ e * x = 2 ^ e * (m * (x / m) + x % m) := by rw [hdm]
            _ = 2 ^ e * (x % m) + m * (2 ^ e * (x / m)) := by ring
            _ = 2 ^ e * (x % m) + 3 * ((m / 3) * (2 ^ e * (x / m))) := by
                congr 1
                rw [← mul_assoc 3 (m / 3), hm_eq]
        omega
      omega
    rw [hdiff, Nat.add_mul_mod_self_left]
  exact ⟨heq, hodd, hge1, hcong⟩

private lemma dvd_243_three_dvd_fin :
    ∀ m : Fin 244, m.val ∣ 243 → 3 ≤ m.val → 3 ∣ m.val := by
  decide +kernel

private lemma pow3_dvd_243 {k : ℕ} (hk : k ≤ 4) : 3 ^ k ∣ 243 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma applyWord_spec :
    ∀ (w : List ℕ) (m m' v' x : ℕ),
      m ∣ 243 → 3 ^ w.length ∣ m → x % 2 = 1 → 2 ≤ x →
      applyMod w m (x % m) = some (m', v') →
      let z := applyWord w x
      z % 2 = 1 ∧
      ¬ 3 ∣ z ∧
      m' = m / 3 ^ w.length ∧
      z % m' = v' ∧
      3 ^ w.length * z ≤ 2 ^ w.sum * x ∧
      syr^[w.length] z = x ∧
      syrExpList w.length z = w.reverse ∧
      (∃ t : ℕ, collatzStep^[t] z = x) := by
  intro w
  induction w with
  | nil =>
    intro m m' v' x hm243 _ hx_odd _ hmod
    simp only [applyMod] at hmod
    split_ifs at hmod with hcond
    injection hmod with hpair
    have hm' : m' = m := (Prod.mk.inj hpair).1.symm
    have hv' : v' = x % m := (Prod.mk.inj hpair).2.symm
    have hle243 : m ≤ 243 := Nat.le_of_dvd (by decide) hm243
    have h3m : 3 ∣ m := dvd_243_three_dvd_fin ⟨m, Nat.lt_succ_of_le hle243⟩ hm243 hcond.1
    have h3x : ¬ 3 ∣ x := by
      intro hdvd
      have h0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h1 : (x % m) % 3 = 0 := by rw [Nat.mod_mod_of_dvd x h3m]; exact h0
      exact hcond.2 h1
    exact ⟨hx_odd, h3x, by simpa using hm', by rw [hm', hv']; rfl,
      by simp [applyWord], by simp [applyWord], by simp [syrExpList], ⟨0, rfl⟩⟩
  | cons e es ih =>
    intro m m' v' x hm243 hpowm hx_odd hx_ge hmod
    simp only [applyMod] at hmod
    split_ifs at hmod with hcond
    have h3m : 3 ∣ m := dvd_trans (by simp [pow_succ'] : 3 ∣ 3 ^ (es.length + 1)) hpowm
    have hstep := stepInv_spec h3m hcond.2.1 hx_ge hcond.2.2
    obtain ⟨h3y, hy_odd, hy_ge1, hy_mod⟩ := hstep
    set y := stepInv e x
    have hy_ge2 : 2 ≤ y := by
      by_contra hlt
      have hy1 : y = 1 := by omega
      rw [hy1] at h3y
      have h2e : 2 ≤ 2 ^ e := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hcond.2.1
      have : 2 ^ e * x ≥ 2 * 3 := by
        have : 3 ≤ x := by omega
        nlinarith only [h2e, this]
      omega
    have hm'_243 : m / 3 ∣ 243 := dvd_trans (Nat.div_dvd_of_dvd h3m) hm243
    have hpow_m' : 3 ^ es.length ∣ m / 3 := by
      obtain ⟨q, hq⟩ := hpowm
      refine ⟨q, ?_⟩
      rw [List.length_cons, pow_succ', mul_assoc] at hq
      rw [hq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    rw [← hy_mod] at hmod
    have hrec := ih (m / 3) m' v' y hm'_243 hpow_m' hy_odd hy_ge2 hmod
    dsimp only at hrec
    obtain ⟨hz_odd, hz3, hm'eq, hz_mod, hscale, hsyr, hlist, t2, ht2⟩ := hrec
    set z := applyWord es y
    have h3m' : m' = m / 3 ^ (es.length + 1) := by
      rw [hm'eq, Nat.div_div_eq_div_mul, pow_succ']
    have hscale' : 3 ^ (es.length + 1) * z ≤ 2 ^ (e + es.sum) * x := by
      calc 3 ^ (es.length + 1) * z
          = 3 * (3 ^ es.length * z) := by rw [pow_succ', mul_assoc]
        _ ≤ 3 * (2 ^ es.sum * y) := Nat.mul_le_mul_left 3 hscale
        _ = 2 ^ es.sum * (3 * y) := by ring
        _ ≤ 2 ^ es.sum * (2 ^ e * x) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (e + es.sum) * x := by rw [pow_add]; ring
    have hsyr_y : syr y = x := by
      unfold syr
      rw [h3y]
      exact oddPart_two_pow_mul e x hx_odd
    have hexp_y : syrExp y = e := by
      unfold syrExp
      rw [h3y]
      exact v2_two_pow_mul e x hx_odd
    have hsyr' : syr^[es.length + 1] z = x := by
      rw [Function.iterate_succ_apply', hsyr, hsyr_y]
    have hlist' : syrExpList (es.length + 1) z = (e :: es).reverse := by
      rw [syrExpList_add es.length 1 z, hlist, hsyr, syrExpList, syrExpList, hexp_y, List.reverse_cons]
    obtain ⟨t1, ht1⟩ := collatz_odd_reach hy_odd h3y
    have hreach' : ∃ t : ℕ, collatzStep^[t] z = x := by
      refine ⟨t1 + t2, ?_⟩
      rw [Function.iterate_add_apply, ht2, ht1]
    exact ⟨hz_odd, hz3, h3m', hz_mod, hscale', hsyr', hlist', hreach'⟩

private lemma applyWord_three_eq {e1 e2 e3 x m' v' : ℕ} (hx5 : 5 ≤ x)
    (hmod : applyMod [e1, e2, e3] 243 (x % 243) = some (m', v')) :
    3 * stepInv e1 x + 1 = 2 ^ e1 * x ∧
    3 * stepInv e2 (stepInv e1 x) + 1 = 2 ^ e2 * stepInv e1 x ∧
    3 * stepInv e3 (stepInv e2 (stepInv e1 x)) + 1 = 2 ^ e3 * stepInv e2 (stepInv e1 x) := by
  simp only [applyMod] at hmod
  split_ifs at hmod with h1 h2 h3 h4
  have hs1 := stepInv_spec (by decide : 3 ∣ 243) h1.2.1 (by omega) h1.2.2
  set y1 := stepInv e1 x
  have hy1_ge2 : 2 ≤ y1 := by
    have h2e : 2 ≤ 2 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1.2.1)
    have : 10 ≤ 2 ^ e1 * x := by nlinarith only [h2e, hx5]
    omega
  rw [← hs1.2.2.2] at h2 h3
  have hs2 := stepInv_spec (by decide : 3 ∣ 243 / 3) h2.2.1 hy1_ge2 h2.2.2
  set y2 := stepInv e2 y1
  have hy2_ge2 : 2 ≤ y2 := by
    by_contra hlt
    have hy21 : y2 = 1 := by omega
    have h2e : 2 ≤ 2 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h2.2.1)
    have hy1_3 : 3 ≤ y1 := by have := hs1.2.1; omega
    have : 6 ≤ 2 ^ e2 * y1 := by nlinarith only [h2e, hy1_3]
    omega
  rw [← hs2.2.2.2] at h3
  have hs3 := stepInv_spec (by decide : 3 ∣ 243 / 3 / 3) h3.2.1 hy2_ge2 h3.2.2
  exact ⟨hs1.1, hs2.1, hs3.1⟩

private lemma applyWord_four_eq {e1 e2 e3 e4 x m' v' : ℕ} (hx5 : 5 ≤ x)
    (hmod : applyMod [e1, e2, e3, e4] 243 (x % 243) = some (m', v')) :
    3 * stepInv e1 x + 1 = 2 ^ e1 * x ∧
    3 * stepInv e2 (stepInv e1 x) + 1 = 2 ^ e2 * stepInv e1 x ∧
    3 * stepInv e3 (stepInv e2 (stepInv e1 x)) + 1 = 2 ^ e3 * stepInv e2 (stepInv e1 x) ∧
    3 * stepInv e4 (stepInv e3 (stepInv e2 (stepInv e1 x))) + 1 =
      2 ^ e4 * stepInv e3 (stepInv e2 (stepInv e1 x)) := by
  simp only [applyMod] at hmod
  split_ifs at hmod with h1 h2 h3 h4 h5
  have hs1 := stepInv_spec (by decide : 3 ∣ 243) h1.2.1 (by omega) h1.2.2
  set y1 := stepInv e1 x
  have hy1_ge2 : 2 ≤ y1 := by
    have h2e : 2 ≤ 2 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1.2.1)
    have : 10 ≤ 2 ^ e1 * x := by nlinarith only [h2e, hx5]
    omega
  rw [← hs1.2.2.2] at h2 h3 h4
  have hs2 := stepInv_spec (by decide : 3 ∣ 243 / 3) h2.2.1 hy1_ge2 h2.2.2
  set y2 := stepInv e2 y1
  have hy2_ge2 : 2 ≤ y2 := by
    by_contra hlt
    have hy21 : y2 = 1 := by omega
    have h2e : 2 ≤ 2 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h2.2.1)
    have hy1_3 : 3 ≤ y1 := by have := hs1.2.1; omega
    have : 6 ≤ 2 ^ e2 * y1 := by nlinarith only [h2e, hy1_3]
    omega
  rw [← hs2.2.2.2] at h3 h4
  have hs3 := stepInv_spec (by decide : 3 ∣ 243 / 3 / 3) h3.2.1 hy2_ge2 h3.2.2
  set y3 := stepInv e3 y2
  have hy3_ge2 : 2 ≤ y3 := by
    by_contra hlt
    have hy31 : y3 = 1 := by omega
    have h2e : 2 ≤ 2 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h3.2.1)
    have hy2_3 : 3 ≤ y2 := by have := hs2.2.1; omega
    have : 6 ≤ 2 ^ e3 * y2 := by nlinarith only [h2e, hy2_3]
    omega
  rw [← hs3.2.2.2] at h4
  have hs4 := stepInv_spec (by decide : 3 ∣ 243 / 3 / 3 / 3) h4.2.1 hy3_ge2 h4.2.2
  exact ⟨hs1.1, hs2.1, hs3.1, hs4.1⟩

private def growthOk : List ℕ → Bool
  | [e1] => decide (2 ≤ e1)
  | [e1, e2] => decide (3 ≤ e1 ∧ e2 = 1)
  | [e1, e2, e3] => decide (5 ≤ e1 + e2 + e3 ∧ e2 ≤ 2 ∧ e3 = 1)
  | [e1, e2, e3, e4] => decide (7 ≤ e1 + e2 + e3 + e4 ∧ e2 + e3 ≤ 3 ∧ e3 ≤ 2 ∧ e4 = 1)
  | _ => false

private lemma allWords_growth_bounds : ∀ w ∈ allWords, growthOk w = true := by
  decide +kernel

private lemma applyWord_gt_self {w : List ℕ} (hw : w ∈ allWords) {x : ℕ}
    (hx5 : 5 ≤ x) (hvalid : (applyMod w 243 (x % 243)).isSome = true) :
    x < applyWord w x := by
  rcases Option.isSome_iff_exists.mp hvalid with ⟨⟨m', v'⟩, hmod⟩
  have hb := allWords_growth_bounds w hw
  match w with
  | [e1] =>
    simp only [growthOk, decide_eq_true_eq] at hb
    have h2e : 4 ≤ 2 ^ e1 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) hb
    simp only [applyWord, stepInv]
    have : 4 * x ≤ 2 ^ e1 * x := Nat.mul_le_mul_right x h2e
    omega
  | [e1, e2] =>
    simp only [growthOk, decide_eq_true_eq] at hb
    obtain ⟨he1, rfl⟩ := hb
    have h2e : 8 ≤ 2 ^ e1 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) he1
    simp only [applyWord, stepInv]
    have : 8 * x ≤ 2 ^ e1 * x := Nat.mul_le_mul_right x h2e
    omega
  | [e1, e2, e3] =>
    simp only [growthOk, decide_eq_true_eq] at hb
    obtain ⟨hsum, he2, rfl⟩ := hb
    obtain ⟨h1, h2, h3⟩ := applyWord_three_eq hx5 hmod
    have h2sum : 32 ≤ 2 ^ (e1 + e2 + 1) := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (e1 + e2 + 1) := Nat.pow_le_pow_right (by decide) hsum
    have h2e2 : 2 ^ (e2 + 1) ≤ 8 := by
      calc 2 ^ (e2 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 8 := by decide
    have hmul_eq : 2 ^ (e1 + e2 + 1) = 2 ^ e1 * 2 ^ e2 * 2 ^ 1 := by
      rw [pow_add, pow_add]
    have h27 : 27 * stepInv 1 (stepInv e2 (stepInv e1 x)) + (9 + 3 * 2 + 2 ^ (e2 + 1)) =
        2 ^ (e1 + e2 + 1) * x := by
      have hp : 2 ^ (e2 + 1) = 2 ^ e2 * 2 := by rw [pow_succ]
      rw [hmul_eq, hp]
      calc 27 * stepInv 1 (stepInv e2 (stepInv e1 x)) + (9 + 3 * 2 + 2 ^ e2 * 2)
          = 9 * (3 * stepInv 1 (stepInv e2 (stepInv e1 x)) + 1) + 6 + 2 ^ e2 * 2 := by ring
        _ = 9 * (2 ^ 1 * stepInv e2 (stepInv e1 x)) + 6 + 2 ^ e2 * 2 := by rw [h3]
        _ = 6 * (3 * stepInv e2 (stepInv e1 x) + 1) + 2 ^ e2 * 2 := by ring
        _ = 6 * (2 ^ e2 * stepInv e1 x) + 2 ^ e2 * 2 := by rw [h2]
        _ = 2 * 2 ^ e2 * (3 * stepInv e1 x + 1) := by ring
        _ = 2 * 2 ^ e2 * (2 ^ e1 * x) := by rw [h1]
        _ = 2 ^ e1 * 2 ^ e2 * 2 ^ 1 * x := by ring
    have hx32 : 32 * x ≤ 2 ^ (e1 + e2 + 1) * x := Nat.mul_le_mul_right x h2sum
    simp only [applyWord]
    omega
  | [e1, e2, e3, e4] =>
    simp only [growthOk, decide_eq_true_eq] at hb
    obtain ⟨hsum, he23, he3, rfl⟩ := hb
    obtain ⟨h1, h2, h3, h4⟩ := applyWord_four_eq hx5 hmod
    have h2sum : 128 ≤ 2 ^ (e1 + e2 + e3 + 1) := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ (e1 + e2 + e3 + 1) := Nat.pow_le_pow_right (by decide) hsum
    have h2e3 : 2 ^ (e3 + 1) ≤ 8 := by
      calc 2 ^ (e3 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 8 := by decide
    have h2e23 : 2 ^ (e2 + e3 + 1) ≤ 16 := by
      calc 2 ^ (e2 + e3 + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 := by decide
    have h81 : 81 * stepInv 1 (stepInv e3 (stepInv e2 (stepInv e1 x))) +
        (27 + 9 * 2 + 3 * 2 ^ (e3 + 1) + 2 ^ (e2 + e3 + 1)) =
        2 ^ (e1 + e2 + e3 + 1) * x := by
      have hp1 : 2 ^ (e3 + 1) = 2 ^ e3 * 2 := by rw [pow_succ]
      have hp2 : 2 ^ (e2 + e3 + 1) = 2 ^ e2 * 2 ^ e3 * 2 := by rw [pow_succ, pow_add]
      have hp3 : 2 ^ (e1 + e2 + e3 + 1) = 2 ^ e1 * 2 ^ e2 * 2 ^ e3 * 2 ^ 1 := by
        rw [pow_add, pow_add, pow_add]
      rw [hp1, hp2, hp3]
      calc 81 * stepInv 1 (stepInv e3 (stepInv e2 (stepInv e1 x))) +
            (27 + 9 * 2 + 3 * (2 ^ e3 * 2) + 2 ^ e2 * 2 ^ e3 * 2)
          = 27 * (3 * stepInv 1 (stepInv e3 (stepInv e2 (stepInv e1 x))) + 1) +
            18 + 3 * (2 ^ e3 * 2) + 2 ^ e2 * 2 ^ e3 * 2 := by ring
        _ = 27 * (2 ^ 1 * stepInv e3 (stepInv e2 (stepInv e1 x))) +
            18 + 3 * (2 ^ e3 * 2) + 2 ^ e2 * 2 ^ e3 * 2 := by rw [h4]
        _ = 18 * (3 * stepInv e3 (stepInv e2 (stepInv e1 x)) + 1) +
            3 * (2 ^ e3 * 2) + 2 ^ e2 * 2 ^ e3 * 2 := by ring
        _ = 18 * (2 ^ e3 * stepInv e2 (stepInv e1 x)) +
            3 * (2 ^ e3 * 2) + 2 ^ e2 * 2 ^ e3 * 2 := by rw [h3]
        _ = 6 * 2 ^ e3 * (3 * stepInv e2 (stepInv e1 x) + 1) + 2 ^ e2 * 2 ^ e3 * 2 := by ring
        _ = 6 * 2 ^ e3 * (2 ^ e2 * stepInv e1 x) + 2 ^ e2 * 2 ^ e3 * 2 := by rw [h2]
        _ = 2 * 2 ^ e2 * 2 ^ e3 * (3 * stepInv e1 x + 1) := by ring
        _ = 2 * 2 ^ e2 * 2 ^ e3 * (2 ^ e1 * x) := by rw [h1]
        _ = 2 ^ e1 * 2 ^ e2 * 2 ^ e3 * 2 ^ 1 * x := by ring
    have hx128 : 128 * x ≤ 2 ^ (e1 + e2 + e3 + 1) * x := Nat.mul_le_mul_right x h2sum
    simp only [applyWord]
    omega
  | [] => simp [growthOk] at hb
  | _ :: _ :: _ :: _ :: _ :: _ => simp [growthOk] at hb

private def parentLenOk : List ℕ → Bool
  | [e1] => decide (2 ≤ e1)
  | [e1, e2] => decide (e1 = 1 ∧ 3 ≤ e2)
  | [e1, e2, e3] => decide (e1 = 1 ∧ ¬ (3 ≤ e2) ∧ ((e2 = 2 ∧ 2 ≤ e3) ∨ (e2 = 1 ∧ 3 ≤ e3)))
  | [e1, e2, e3, _] => decide (e1 = 1 ∧ ¬ (3 ≤ e2) ∧ ¬ ((e2 = 2 ∧ 2 ≤ e3) ∨ (e2 = 1 ∧ 3 ≤ e3)))
  | _ => false

private lemma allWords_parentLenOk : ∀ w ∈ allWords, parentLenOk w.reverse = true := by
  decide +kernel

private lemma parentLen_of_allWords {w : List ℕ} (hw : w ∈ allWords) {z : ℕ}
    (hlist : syrExpList w.length z = w.reverse) :
    parentLen z = w.length := by
  have hok := allWords_parentLenOk w hw
  have hlen : w.length = w.reverse.length := List.length_reverse.symm
  rw [hlen] at hlist ⊢
  match hr : w.reverse with
  | [e1] =>
    rw [hr] at hok hlist
    simp only [parentLenOk, decide_eq_true_eq] at hok
    simp only [List.length_cons, List.length_nil, syrExpList, List.cons.injEq, and_true] at hlist
    simp only [parentLen, hlist, if_pos hok, List.length_cons, List.length_nil]
  | [e1, e2] =>
    rw [hr] at hok hlist
    simp only [parentLenOk, decide_eq_true_eq] at hok
    simp only [List.length_cons, List.length_nil, syrExpList, List.cons.injEq, and_true] at hlist
    obtain ⟨h1, h2⟩ := hlist
    have hnot1 : ¬ (2 ≤ e1) := by omega
    simp only [parentLen, h1, h2, if_neg hnot1, if_pos hok.2, List.length_cons, List.length_nil]
  | [e1, e2, e3] =>
    rw [hr] at hok hlist
    simp only [parentLenOk, decide_eq_true_eq] at hok
    simp only [List.length_cons, List.length_nil, syrExpList, List.cons.injEq, and_true] at hlist
    obtain ⟨h1, h2, h3⟩ := hlist
    have hnot1 : ¬ (2 ≤ e1) := by omega
    simp only [parentLen, h1, h2, h3, if_neg hnot1, if_neg hok.2.1, if_pos hok.2.2,
      List.length_cons, List.length_nil]
  | [e1, e2, e3, e4] =>
    rw [hr] at hok hlist
    simp only [parentLenOk, decide_eq_true_eq] at hok
    simp only [List.length_cons, List.length_nil, syrExpList, List.cons.injEq, and_true] at hlist
    obtain ⟨h1, h2, h3, _⟩ := hlist
    have hnot1 : ¬ (2 ≤ e1) := by omega
    simp only [parentLen, h1, h2, h3, if_neg hnot1, if_neg hok.2.1, if_neg hok.2.2,
      List.length_cons, List.length_nil]
  | [] => rw [hr] at hok; simp [parentLenOk] at hok
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hr] at hok; simp [parentLenOk] at hok

private lemma parent_applyWord {w : List ℕ} (hw : w ∈ allWords) {x : ℕ}
    (hx5 : 5 ≤ x) (hx_odd : x % 2 = 1) (hvalid : (applyMod w 243 (x % 243)).isSome = true) :
    parent (applyWord w x) = x ∧ parentLen (applyWord w x) = w.length := by
  rcases Option.isSome_iff_exists.mp hvalid with ⟨⟨m', v'⟩, hmod⟩
  have hpow : 3 ^ w.length ∣ 243 := pow3_dvd_243 (allWords_len_le4 w hw)
  have hspec := applyWord_spec w 243 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
  dsimp only at hspec
  have hplen := parentLen_of_allWords hw hspec.2.2.2.2.2.2.1
  refine ⟨?_, hplen⟩
  unfold parent
  rw [hplen]
  exact hspec.2.2.2.2.2.1

private lemma qCoeff_div_le_rpow {w : List ℕ} (hw : w ∈ allWords) :
    ((qCoeff w : ℝ) / 1000) ≤ ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) ^ ((3 : ℝ) / 5) := by
  have hmul_nat := qCoeff_pow5_le w hw
  have hmul_r : ((qCoeff w : ℝ) ^ 5) * ((2 ^ w.sum : ℝ) ^ 3) ≤
      (1000 : ℝ) ^ 5 * ((3 ^ w.length : ℝ) ^ 3) := by
    exact_mod_cast hmul_nat
  have hdiv_r : (((qCoeff w : ℝ) / 1000) ^ (5 : ℕ)) ≤
      (((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) ^ (3 : ℕ)) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hmul_r]
  have hrpow_in : (((qCoeff w : ℝ) / 1000) ^ (5 : ℝ)) ≤
      (((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) ^ (3 : ℝ)) := by
    simpa [Real.rpow_natCast] using hdiv_r
  have hfifth := Real.rpow_le_rpow (by positivity) hrpow_in (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hfifth
  norm_num at hfifth
  exact hfifth

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma rhsSum_eq_finset_sum (r : ℕ) :
    rhsSum r = ∑ w ∈ (validWords r).toFinset, rhsTerm r w := by
  unfold rhsSum
  rw [foldl_add_eq_sum, zero_add]
  have hnd : (validWords r).Nodup := allWords_nodup.filter _
  rw [List.sum_toFinset _ hnd]

private lemma exists_good_tree (X : ℕ) :
    ∀ d x : ℕ, d = X - x → 5 ≤ x → x < X → x % 2 = 1 → ¬ 3 ∣ x →
      ∃ S : Finset ℕ,
        (∀ z ∈ S, x ≤ z ∧ z < X ∧ z % 2 = 1 ∧ ¬ 3 ∣ z ∧
          (∃ t : ℕ, collatzStep^[t] z = x) ∧
          (z ≠ x → parent z ∈ S ∧ parent z < z)) ∧
        ((weight (x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
          ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤ (S.card : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hd hx5 hxX hx_odd hx3
    have hrx3 : (x % 243) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 243)]
      exact fun h => hx3 (Nat.dvd_of_mod_eq_zero h)
    have hrx_lt : x % 243 < 243 := Nat.mod_lt x (by decide)
    have hw_le100 : weight (x % 243) ≤ 100 := weight_le_100 ⟨x % 243, hrx_lt⟩
    by_cases hsmall : X ≤ 342 * x
    · refine ⟨{x}, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ⟨le_rfl, hxX, hx_odd, hx3, ⟨0, rfl⟩, fun h => absurd rfl h⟩
      · simp only [Finset.card_singleton, Nat.cast_one]
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
        have hdiv : (X : ℝ) / (x : ℝ) ≤ 342 := by
          rw [div_le_iff₀ hx_pos]
          exact_mod_cast hsmall
        have hrp : ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤ (342 : ℝ) ^ ((3 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        have hwR : (weight (x % 243) : ℝ) ≤ 100 := by exact_mod_cast hw_le100
        have h342_pos : (0 : ℝ) < (342 : ℝ) ^ ((3 : ℝ) / 5) := by positivity
        have hstep1 :
            ((weight (x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
            ((weight (x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              (342 : ℝ) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
        have hstep2 :
            ((weight (x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              (342 : ℝ) ^ ((3 : ℝ) / 5) = (weight (x % 243) : ℝ) / 100 := by
          field_simp
        linarith only [hstep1, hstep2, hwR]
    · have hbig : 342 * x < X := by omega
      let V := (validWords (x % 243)).toFinset
      have hchild : ∀ w : List ℕ, w ∈ V →
          ∃ S : Finset ℕ,
            (∀ z ∈ S, applyWord w x ≤ z ∧ z < X ∧ z % 2 = 1 ∧ ¬ 3 ∣ z ∧
              (∃ t : ℕ, collatzStep^[t] z = applyWord w x) ∧
              (z ≠ applyWord w x → parent z ∈ S ∧ parent z < z)) ∧
            ((weight (applyWord w x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              ((X : ℝ) / (applyWord w x : ℝ)) ^ ((3 : ℝ) / 5) ≤ (S.card : ℝ) := by
        intro w hwV
        have hw_mem : w ∈ validWords (x % 243) := List.mem_toFinset.mp hwV
        have hw_all : w ∈ allWords := (List.mem_filter.mp hw_mem).1
        have hw_some : (applyMod w 243 (x % 243)).isSome = true := (List.mem_filter.mp hw_mem).2
        rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
        have hpow : 3 ^ w.length ∣ 243 := pow3_dvd_243 (allWords_len_le4 w hw_all)
        have hspec := applyWord_spec w 243 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
        dsimp only at hspec
        have hgt : x < applyWord w x := applyWord_gt_self hw_all hx5 hw_some
        have hlt342 : applyWord w x < 342 * x := by
          have hsc := allWords_scale_lt w hw_all
          have hmul : 3 ^ w.length * applyWord w x < 3 ^ w.length * (342 * x) := by
            calc 3 ^ w.length * applyWord w x ≤ 2 ^ w.sum * x := hspec.2.2.2.2.1
              _ < (342 * 3 ^ w.length) * x := Nat.mul_lt_mul_of_pos_right hsc (by omega)
              _ = 3 ^ w.length * (342 * x) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hyX : applyWord w x < X := lt_trans hlt342 hbig
        have hd' : X - applyWord w x < d := by omega
        exact ih (X - applyWord w x) hd' (applyWord w x) rfl (by omega) hyX hspec.1 hspec.2.1
      choose Sfun hSfun using hchild
      let Sbig : Finset ℕ := V.biUnion (fun w => if h : w ∈ V then Sfun w h else ∅)
      let S : Finset ℕ := insert x Sbig
      have hdisj : Set.PairwiseDisjoint (V : Set (List ℕ)) (fun w => if h : w ∈ V then Sfun w h else ∅) := by
        intro w1 hw1 w2 hw2 hne
        have hw1V : w1 ∈ V := hw1
        have hw2V : w2 ∈ V := hw2
        simp only [Function.onFun, dif_pos hw1V, dif_pos hw2V]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hcontra : ∀ n : ℕ, ∀ u : ℕ, u = n → u ∈ Sfun w1 hw1V → u ∈ Sfun w2 hw2V → w1 = w2 := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            intro u hu hu1 hu2
            have h1 := (hSfun w1 hw1V).1 u hu1
            have h2 := (hSfun w2 hw2V).1 u hu2
            have hw1_all : w1 ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hw1V)).1
            have hw1_some : (applyMod w1 243 (x % 243)).isSome = true :=
              (List.mem_filter.mp (List.mem_toFinset.mp hw1V)).2
            have hw2_all : w2 ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hw2V)).1
            have hw2_some : (applyMod w2 243 (x % 243)).isSome = true :=
              (List.mem_filter.mp (List.mem_toFinset.mp hw2V)).2
            have hgt1 : x < applyWord w1 x := applyWord_gt_self hw1_all hx5 hw1_some
            have hgt2 : x < applyWord w2 x := applyWord_gt_self hw2_all hx5 hw2_some
            have hp1 := parent_applyWord hw1_all hx5 hx_odd hw1_some
            have hp2 := parent_applyWord hw2_all hx5 hx_odd hw2_some
            by_cases heq1 : u = applyWord w1 x
            · by_cases heq2 : u = applyWord w2 x
              · have hy_eq : applyWord w1 x = applyWord w2 x := by omega
                rcases Option.isSome_iff_exists.mp hw1_some with ⟨⟨m1, v1⟩, hmod1⟩
                rcases Option.isSome_iff_exists.mp hw2_some with ⟨⟨m2, v2⟩, hmod2⟩
                have hs1 := applyWord_spec w1 243 m1 v1 x dvd_rfl (pow3_dvd_243 (allWords_len_le4 w1 hw1_all)) hx_odd (by omega) hmod1
                have hs2 := applyWord_spec w2 243 m2 v2 x dvd_rfl (pow3_dvd_243 (allWords_len_le4 w2 hw2_all)) hx_odd (by omega) hmod2
                dsimp only at hs1 hs2
                have hlen_eq : w1.length = w2.length := by rw [← hp1.2, hy_eq, hp2.2]
                have hrev_eq : w1.reverse = w2.reverse := by
                  rw [← hs1.2.2.2.2.2.2.1, hy_eq, hlen_eq, hs2.2.2.2.2.2.2.1]
                exact List.reverse_injective hrev_eq
              · obtain ⟨hpar_mem, _⟩ := h2.2.2.2.2.2 heq2
                have hle2 := ((hSfun w2 hw2V).1 (parent u) hpar_mem).1
                rw [heq1, hp1.1] at hle2
                omega
            · by_cases heq2 : u = applyWord w2 x
              · obtain ⟨hpar_mem, _⟩ := h1.2.2.2.2.2 heq1
                have hle1 := ((hSfun w1 hw1V).1 (parent u) hpar_mem).1
                rw [heq2, hp2.1] at hle1
                omega
              · obtain ⟨hp1m, hp1lt⟩ := h1.2.2.2.2.2 heq1
                obtain ⟨hp2m, _⟩ := h2.2.2.2.2.2 heq2
                exact ihn (parent u) (by omega) (parent u) rfl hp1m hp2m
        exact hne (hcontra z z rfl hz1 hz2)
      refine ⟨S, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzbig
        · exact ⟨le_rfl, hxX, hx_odd, hx3, ⟨0, rfl⟩, fun h => absurd rfl h⟩
        · obtain ⟨w, hwV, hzw⟩ := Finset.mem_biUnion.mp hzbig
          rw [dif_pos hwV] at hzw
          have hzw_prop := (hSfun w hwV).1 z hzw
          have hw_all : w ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hwV)).1
          have hw_some : (applyMod w 243 (x % 243)).isSome = true :=
            (List.mem_filter.mp (List.mem_toFinset.mp hwV)).2
          have hgt : x < applyWord w x := applyWord_gt_self hw_all hx5 hw_some
          have hpar := parent_applyWord hw_all hx5 hx_odd hw_some
          rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
          have hspec := applyWord_spec w 243 m' v' x dvd_rfl (pow3_dvd_243 (allWords_len_le4 w hw_all)) hx_odd (by omega) hmod
          dsimp only at hspec
          obtain ⟨t1, ht1⟩ := hspec.2.2.2.2.2.2.2
          obtain ⟨t2, ht2⟩ := hzw_prop.2.2.2.2.1
          refine ⟨le_trans (le_of_lt hgt) hzw_prop.1, hzw_prop.2.1, hzw_prop.2.2.1, hzw_prop.2.2.2.1,
            ⟨t1 + t2, by rw [Function.iterate_add_apply, ht2, ht1]⟩, ?_⟩
          intro _
          by_cases hzy : z = applyWord w x
          · rw [hzy, hpar.1]
            exact ⟨Finset.mem_insert_self x Sbig, hgt⟩
          · obtain ⟨hpm, hplt⟩ := hzw_prop.2.2.2.2.2 hzy
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hwV, ?_⟩), hplt⟩
            rw [dif_pos hwV]
            exact hpm
      · have hcard_sub : Sbig.card ≤ S.card := Finset.card_le_card (Finset.subset_insert x Sbig)
        have hcard_eq : Sbig.card = ∑ w ∈ V, (if h : w ∈ V then Sfun w h else ∅).card :=
          Finset.card_biUnion hdisj
        have hterm : ∀ w ∈ V,
            (rhsTerm (x % 243) w : ℝ) / (1000 * 100 * (342 : ℝ) ^ ((3 : ℝ) / 5)) *
              ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
            ((if h : w ∈ V then Sfun w h else ∅).card : ℝ) := by
          intro w hwV
          rw [dif_pos hwV]
          have hw_all : w ∈ allWords := (List.mem_filter.mp (List.mem_toFinset.mp hwV)).1
          have hw_some : (applyMod w 243 (x % 243)).isSome = true :=
            (List.mem_filter.mp (List.mem_toFinset.mp hwV)).2
          rcases Option.isSome_iff_exists.mp hw_some with ⟨⟨m', v'⟩, hmod⟩
          unfold rhsTerm
          rw [hmod]
          have hpow : 3 ^ w.length ∣ 243 := pow3_dvd_243 (allWords_len_le4 w hw_all)
          have hspec := applyWord_spec w 243 m' v' x dvd_rfl hpow hx_odd (by omega) hmod
          dsimp only at hspec
          have hm'_dvd : m' ∣ 243 := by
            rw [hspec.2.2.1]
            exact Nat.div_dvd_of_dvd hpow
          have hminw : minLiftWeight m' v' ≤ weight (applyWord w x % 243) :=
            minLiftWeight_le hm'_dvd hspec.2.2.2.1
          have hminwR : (minLiftWeight m' v' : ℝ) ≤ (weight (applyWord w x % 243) : ℝ) := by
            exact_mod_cast hminw
          have hy_pos : (0 : ℝ) < (applyWord w x : ℝ) := by
            have hgt := applyWord_gt_self hw_all hx5 hw_some
            exact_mod_cast (by omega : 0 < applyWord w x)
          have hratio : ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) * ((X : ℝ) / (x : ℝ)) ≤
              (X : ℝ) / (applyWord w x : ℝ) := by
            have hscR : (3 ^ w.length : ℝ) * (applyWord w x : ℝ) ≤ (2 ^ w.sum : ℝ) * (x : ℝ) := by
              exact_mod_cast hspec.2.2.2.2.1
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hy_pos]
            have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
            nlinarith only [hscR, hX0]
          have hrp_le :
              ((3 ^ w.length : ℝ) / (2 ^ w.sum : ℝ)) ^ ((3 : ℝ) / 5) *
                ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
              ((X : ℝ) / (applyWord w x : ℝ)) ^ ((3 : ℝ) / 5) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) hratio (by norm_num)
          have hq := qCoeff_div_le_rpow hw_all
          have hih := (hSfun w hwV).2
          have hcomb : ((qCoeff w : ℝ) / 1000) * ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
              ((X : ℝ) / (applyWord w x : ℝ)) ^ ((3 : ℝ) / 5) :=
            le_trans (mul_le_mul_of_nonneg_right hq (by positivity)) hrp_le
          have hstep :
              ((qCoeff w * minLiftWeight m' v' : ℕ) : ℝ) / (1000 * 100 * (342 : ℝ) ^ ((3 : ℝ) / 5)) *
                ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
              ((weight (applyWord w x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
                ((X : ℝ) / (applyWord w x : ℝ)) ^ ((3 : ℝ) / 5) := by
            push_cast
            have h1 : (qCoeff w : ℝ) * (minLiftWeight m' v' : ℝ) /
                (1000 * 100 * (342 : ℝ) ^ ((3 : ℝ) / 5)) * ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) =
                ((minLiftWeight m' v' : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
                  (((qCoeff w : ℝ) / 1000) * ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5)) := by ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_left hcomb (by positivity :
              (0 : ℝ) ≤ (minLiftWeight m' v' : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5)))
            have h3 := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hminwR (by positivity :
                (0 : ℝ) ≤ 100 * (342 : ℝ) ^ ((3 : ℝ) / 5)))
              (by positivity : (0 : ℝ) ≤ ((X : ℝ) / (applyWord w x : ℝ)) ^ ((3 : ℝ) / 5))
            exact le_trans h2 h3
          exact le_trans hstep hih
        have hsum_le := Finset.sum_le_sum hterm
        rw [← Finset.sum_mul, ← Finset.sum_div] at hsum_le
        have hcast_sum :
            (∑ w ∈ V, (rhsTerm (x % 243) w : ℝ)) = (rhsSum (x % 243) : ℝ) := by
          rw [← Nat.cast_sum, ← rhsSum_eq_finset_sum]
        rw [hcast_sum] at hsum_le
        have hcert := cert_ok ⟨x % 243, hrx_lt⟩ hrx3
        have hcertR : (1000 : ℝ) * (weight (x % 243) : ℝ) ≤ (rhsSum (x % 243) : ℝ) := by
          exact_mod_cast hcert
        have hcardR : (∑ w ∈ V, ((if h : w ∈ V then Sfun w h else ∅).card : ℝ)) ≤ (S.card : ℝ) := by
          rw [← Nat.cast_sum, ← hcard_eq]
          exact_mod_cast hcard_sub
        have hfinal :
            ((weight (x % 243) : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
            ((rhsSum (x % 243) : ℝ) / (1000 * 100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) *
              ((X : ℝ) / (x : ℝ)) ^ ((3 : ℝ) / 5) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h342_pos : (0 : ℝ) < (342 : ℝ) ^ ((3 : ℝ) / 5) := by positivity
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hcertR, h342_pos]
        exact le_trans hfinal (le_trans hsum_le hcardR)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3.H1 := by
  classical
  intro b hb5
  have hb5_ge : 5 ≤ b := by omega
  have hb_odd : b % 2 = 1 := by omega
  have hb3 : ¬ 3 ∣ b := by omega
  refine ⟨1607578125000 * b ^ 3, by positivity, ?_⟩
  intro X hXb
  obtain ⟨S, hSprop, hScard⟩ := exists_good_tree X (X - b) b rfl hb5_ge hXb hb_odd hb3
  let Target := (Finset.range X).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  have hsub : S ⊆ Target := by
    intro z hz
    have hp := hSprop z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hcard_le : (S.card : ℝ) ≤ (Target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hrb_lt : b % 243 < 243 := Nat.mod_lt b (by decide)
  have hrb3 : (b % 243) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd b (by decide : 3 ∣ 243)]
    omega
  have hw12 : 12 ≤ weight (b % 243) := (weight_bounds ⟨b % 243, hrb_lt⟩ hrb3).1
  have hw12R : (12 : ℝ) ≤ (weight (b % 243) : ℝ) := by exact_mod_cast hw12
  have hlow :
      ((12 : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) * ((X : ℝ) / (b : ℝ)) ^ ((3 : ℝ) / 5) ≤
        (Target.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hw12R (by positivity : (0 : ℝ) ≤ 100 * (342 : ℝ) ^ ((3 : ℝ) / 5)))
      (by positivity : (0 : ℝ) ≤ ((X : ℝ) / (b : ℝ)) ^ ((3 : ℝ) / 5))
    exact le_trans h1 (le_trans hScard hcard_le)
  have hpow5 :
      (((12 : ℝ) / (100 * (342 : ℝ) ^ ((3 : ℝ) / 5))) * ((X : ℝ) / (b : ℝ)) ^ ((3 : ℝ) / 5)) ^ 5 ≤
        (Target.card : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hlow 5
  have hp342 : ((342 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) = (342 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 342)]
    norm_num
  have hpXb : (((X : ℝ) / (b : ℝ)) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) = ((X : ℝ) / (b : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, div_pow, mul_pow, hp342, hpXb, div_pow] at hpow5
  have hXR : (X : ℝ) ^ 3 ≤ ((1607578125000 * b ^ 3 : ℕ) : ℝ) * (Target.card : ℝ) ^ 5 := by
    have hden_pos : (0 : ℝ) < (100 : ℝ) ^ 5 * (342 : ℝ) ^ 3 * (b : ℝ) ^ 3 := by positivity
    have h1 : (12 : ℝ) ^ 5 / ((100 : ℝ) ^ 5 * (342 : ℝ) ^ 3) * ((X : ℝ) ^ 3 / (b : ℝ) ^ 3) =
        ((12 : ℝ) ^ 5 * (X : ℝ) ^ 3) / ((100 : ℝ) ^ 5 * (342 : ℝ) ^ 3 * (b : ℝ) ^ 3) := by ring
    rw [h1, div_le_iff₀ hden_pos] at hpow5
    push_cast
    linarith only [hpow5]
  have hnat : X ^ 3 ≤ (1607578125000 * b ^ 3) * Target.card ^ 5 := by
    have : ((X ^ 3 : ℕ) : ℝ) ≤ (((1607578125000 * b ^ 3) * Target.card ^ 5 : ℕ) : ℝ) := by
      push_cast at hXR ⊢
      exact hXR
    exact_mod_cast this
  exact hnat
