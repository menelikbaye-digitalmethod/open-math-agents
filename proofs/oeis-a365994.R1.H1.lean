import OMAReductions.R_oeis_a365994_R1

/-!
# Proof of `oeis-a365994.R1.H1` (`n <= 100` trajectories terminate)

Verifies all trajectories for `1 <= n <= 100` in the Lean kernel using:
1. A Pratt primality BST (`PBST`) verified sound via `lucas_primality`.
2. A divisor-enumeration + trajectory BST (`NBST`) verifying exact `succs`
   emptiness / minimum successor transitions in `OMA.S_oeis_a365994`.
-/

namespace OMA.A365994H1

open OMA.S_oeis_a365994

/-! ## Fuel-based kernel arithmetic -/

def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, mod, acc =>
      if exp = 0 then acc
      else
        let acc' := if exp % 2 = 1 then (acc * base) % mod else acc
        modPowAux fuel ((base * base) % mod) (exp / 2) mod acc'

def modPow (a e m : ℕ) : ℕ :=
  modPowAux 60 (a % m) e m (1 % m) % m

private lemma modPowAux_spec :
    ∀ fuel base exp mod acc : ℕ, exp < 2 ^ fuel →
      modPowAux fuel base exp mod acc % mod = (acc * base ^ exp) % mod
  | 0, _, exp, _, acc, hexp => by
      have h0 : exp = 0 := by simpa using hexp
      subst h0
      simp [modPowAux]
  | fuel + 1, base, exp, mod, acc, hexp => by
      by_cases hz : exp = 0
      · subst hz
        simp [modPowAux]
      · simp only [modPowAux, hz, ↓reduceIte]
        have hlt : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [modPowAux_spec fuel ((base * base) % mod) (exp / 2) mod _ hlt]
        have hpowmod : ((base * base) % mod) ^ (exp / 2) % mod = (base * base) ^ (exp / 2) % mod :=
          (Nat.pow_mod (base * base) (exp / 2) mod).symm
        have hmul : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
          rw [← pow_two, ← pow_mul, mul_comm]
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
          have hpow : base * base ^ (2 * (exp / 2)) = base ^ exp := by
            conv_rhs => rw [hexp_eq, pow_succ']
          calc ((acc * base) % mod * ((base * base) % mod) ^ (exp / 2)) % mod
              = (((acc * base) % mod % mod) * (((base * base) % mod) ^ (exp / 2) % mod)) % mod :=
                  Nat.mul_mod _ _ mod
            _ = (((acc * base) % mod) * (base ^ (2 * (exp / 2)) % mod)) % mod := by
                  rw [Nat.mod_mod, hpowmod, hmul]
            _ = (acc * base * base ^ (2 * (exp / 2))) % mod := (Nat.mul_mod _ _ mod).symm
            _ = (acc * base ^ exp) % mod := by
                  rw [mul_assoc, hpow]
        · simp only [hodd, ↓reduceIte]
          have heven : exp % 2 = 0 := by omega
          have hexp_eq : 2 * (exp / 2) = exp := by omega
          calc (acc * ((base * base) % mod) ^ (exp / 2)) % mod
              = (acc % mod * (((base * base) % mod) ^ (exp / 2) % mod)) % mod :=
                  Nat.mul_mod _ _ mod
            _ = (acc % mod * (base ^ (2 * (exp / 2)) % mod)) % mod := by
                  rw [hpowmod, hmul]
            _ = (acc * base ^ (2 * (exp / 2))) % mod := (Nat.mul_mod _ _ mod).symm
            _ = (acc * base ^ exp) % mod := by rw [hexp_eq]

lemma modPow_spec {a e m : ℕ} (he : e < 2 ^ 60) : modPow a e m = a ^ e % m := by
  unfold modPow
  rw [modPowAux_spec 60 (a % m) e m (1 % m) he]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

def zeroFreeFuel : ℕ → ℕ → Bool
  | 0, n => n == 0
  | f + 1, n => if n == 0 then true else (n % 10 != 0) && zeroFreeFuel f (n / 10)

lemma zeroFreeFuel_iff :
    ∀ f n : ℕ, n < 10 ^ f → (zeroFreeFuel f n = true ↔ zeroFree n)
  | 0, n, hn => by
      have h0 : n = 0 := by simpa using hn
      subst h0
      simp [zeroFreeFuel, zeroFree]
  | f + 1, n, hn => by
      by_cases h0 : n = 0
      · subst h0
        simp [zeroFreeFuel, zeroFree]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 10 < 10 ^ f := by
          have : 10 ^ (f + 1) = 10 * 10 ^ f := by ring
          omega
        have hdig : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
          Nat.digits_def' (by decide : 1 < 10) hn_pos
        simp only [zeroFreeFuel, beq_iff_eq, h0, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
        rw [zeroFreeFuel_iff f (n / 10) hlt]
        unfold zeroFree
        rw [hdig, List.mem_cons, not_or]
        exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩

def lenDigitsFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n == 0 then 0 else 1 + lenDigitsFuel f (n / 10)

lemma lenDigitsFuel_eq :
    ∀ f n : ℕ, n < 10 ^ f → lenDigitsFuel f n = (Nat.digits 10 n).length
  | 0, n, hn => by
      have h0 : n = 0 := by simpa using hn
      subst h0
      simp [lenDigitsFuel]
  | f + 1, n, hn => by
      by_cases h0 : n = 0
      · subst h0
        simp [lenDigitsFuel]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 10 < 10 ^ f := by
          have : 10 ^ (f + 1) = 10 * 10 ^ f := by ring
          omega
        have hdig : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
          Nat.digits_def' (by decide : 1 < 10) hn_pos
        simp only [lenDigitsFuel, beq_iff_eq, h0, ↓reduceIte]
        rw [hdig, List.length_cons, lenDigitsFuel_eq f (n / 10) hlt]
        omega

/-! ## Divisor enumeration and successor verification -/

def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodList rest

def mulPows (p e : ℕ) (acc : List ℕ) : List ℕ :=
  (List.range (e + 1)).flatMap (fun i => acc.map (fun d => p ^ i * d))

def divList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => mulPows p e (divList rest)

lemma mem_of_prime_dvd_prodList :
    ∀ fs : List (ℕ × ℕ), (∀ pe ∈ fs, pe.1.Prime) → ∀ {q : ℕ}, q.Prime → q ∣ prodList fs →
      ∃ e, (q, e) ∈ fs
  | [], _, q, hq, hdvd => by
      have h1 : q = 1 := Nat.dvd_one.mp hdvd
      exact absurd h1 hq.ne_one
  | (p, e) :: rest, hpr, q, hq, hdvd => by
      simp only [prodList] at hdvd
      rcases hq.dvd_mul.mp hdvd with hqp | hqr
      · have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
        have hp_pr : p.Prime := hpr (p, e) List.mem_cons_self
        have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hq_dvd_p
        subst hqp_eq
        exact ⟨e, List.mem_cons_self⟩
      · obtain ⟨e', he'⟩ :=
          mem_of_prime_dvd_prodList rest (fun pe h => hpr pe (List.mem_cons_of_mem _ h)) hq hqr
        exact ⟨e', List.mem_cons_of_mem _ he'⟩

lemma mem_mulPows_iff (p e : ℕ) (acc : List ℕ) (d : ℕ) :
    d ∈ mulPows p e acc ↔ ∃ i ≤ e, ∃ d' ∈ acc, p ^ i * d' = d := by
  simp only [mulPows, List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff]

lemma mem_divList_iff :
    ∀ fs : List (ℕ × ℕ), (∀ pe ∈ fs, pe.1.Prime) → ∀ d : ℕ, d ∈ divList fs ↔ d ∣ prodList fs
  | [], _, d => by
      simp [divList, prodList, Nat.dvd_one]
  | (p, e) :: rest, hpr, d => by
      have hp : p.Prime := hpr (p, e) List.mem_cons_self
      have hrest := mem_divList_iff rest (fun pe h => hpr pe (List.mem_cons_of_mem _ h))
      simp only [divList, prodList, mem_mulPows_iff]
      constructor
      · rintro ⟨i, hi, d', hd', rfl⟩
        have hpi : p ^ i ∣ p ^ e := Nat.pow_dvd_pow p hi
        have hd'' : d' ∣ prodList rest := (hrest d').mp hd'
        exact mul_dvd_mul hpi hd''
      · intro hdvd
        rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
        rcases (Nat.dvd_prime_pow hp).mp hu with ⟨i, hi, rfl⟩
        exact ⟨i, hi, v, (hrest v).mpr hv, rfl⟩

def succsList (k : ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  (divList fs).filterMap (fun d =>
    if zeroFreeFuel 22 d && zeroFreeFuel 22 (k / d) then
      some (d * 10 ^ (lenDigitsFuel 22 (k / d) + 1) + k / d)
    else none)

lemma toFinset_succsList {k : ℕ} {fs : List (ℕ × ℕ)} (hk0 : 0 < k) (hkB : k < 10 ^ 22)
    (hprod : prodList fs = k) (hpr : ∀ pe ∈ fs, pe.1.Prime) :
    (succsList k fs).toFinset = succs k := by
  ext x
  simp only [List.mem_toFinset, succsList, List.mem_filterMap, succs, Finset.mem_image,
    Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨d, hd_mem, hx⟩
    have hd_dvd : d ∣ k := hprod ▸ (mem_divList_iff fs hpr d).mp hd_mem
    have hd_le : d ≤ k := Nat.le_of_dvd hk0 hd_dvd
    have hq_le : k / d ≤ k := Nat.div_le_self k d
    have hdB : d < 10 ^ 22 := lt_of_le_of_lt hd_le hkB
    have hqB : k / d < 10 ^ 22 := lt_of_le_of_lt hq_le hkB
    split_ifs at hx with hc
    simp only [Option.some.injEq] at hx
    simp only [Bool.and_eq_true] at hc
    refine ⟨d, ⟨⟨hd_dvd, hk0.ne'⟩,
      (zeroFreeFuel_iff 22 d hdB).mp hc.1,
      (zeroFreeFuel_iff 22 (k / d) hqB).mp hc.2⟩, ?_⟩
    rw [lenDigitsFuel_eq 22 (k / d) hqB] at hx
    exact hx
  · rintro ⟨d, ⟨⟨hd_dvd, _⟩, hzd, hzq⟩, hx⟩
    have hd_mem : d ∈ divList fs := (mem_divList_iff fs hpr d).mpr (hprod ▸ hd_dvd)
    have hd_le : d ≤ k := Nat.le_of_dvd hk0 hd_dvd
    have hq_le : k / d ≤ k := Nat.div_le_self k d
    have hdB : d < 10 ^ 22 := lt_of_le_of_lt hd_le hkB
    have hqB : k / d < 10 ^ 22 := lt_of_le_of_lt hq_le hkB
    have hcd : zeroFreeFuel 22 d = true := (zeroFreeFuel_iff 22 d hdB).mpr hzd
    have hcq : zeroFreeFuel 22 (k / d) = true := (zeroFreeFuel_iff 22 (k / d) hqB).mpr hzq
    refine ⟨d, hd_mem, ?_⟩
    simp only [hcd, hcq, Bool.and_self, ↓reduceIte, Option.some.injEq]
    rw [lenDigitsFuel_eq 22 (k / d) hqB]
    exact hx

def minListAux : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, x :: xs => minListAux (min acc x) xs

def minList : List ℕ → Option ℕ
  | [] => none
  | x :: xs => some (minListAux x xs)

private lemma minListAux_le : ∀ (l : List ℕ) (acc : ℕ),
    minListAux acc l ≤ acc ∧ ∀ y ∈ l, minListAux acc l ≤ y
  | [], acc => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, acc => by
      have ih := minListAux_le xs (min acc x)
      refine ⟨ih.1.trans (min_le_left _ _), ?_⟩
      rintro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ih.1.trans (min_le_right _ _)
      · exact ih.2 y hy'

private lemma minListAux_mem : ∀ (l : List ℕ) (acc : ℕ),
    minListAux acc l = acc ∨ minListAux acc l ∈ l
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
      rcases minListAux_mem xs (min acc x) with h | h
      · dsimp [minListAux]
        rw [h]
        rcases min_choice acc x with hmin | hmin
        · exact Or.inl hmin
        · exact Or.inr (by rw [hmin]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

lemma minList_some_step {l : List ℕ} {k k' : ℕ}
    (hfin : l.toFinset = succs k) (hmin : minList l = some k') :
    step k = k' := by
  cases l with
  | nil => simp [minList] at hmin
  | cons x xs =>
      simp only [minList, Option.some.injEq] at hmin
      have hle := minListAux_le xs x
      have hmem : k' ∈ x :: xs := by
        rw [← hmin]
        rcases minListAux_mem xs x with heq | hmem'
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hmem'
      have hk'_mem : k' ∈ succs k := by
        rw [← hfin, List.mem_toFinset]
        exact hmem
      have hne : (succs k).Nonempty := ⟨k', hk'_mem⟩
      unfold step
      rw [dif_pos hne]
      apply le_antisymm
      · exact Finset.min'_le _ k' hk'_mem
      · apply Finset.le_min'
        intro y hy
        rw [← hfin, List.mem_toFinset] at hy
        rw [← hmin]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hle.1
        · exact hle.2 y hy'

/-! ## Pratt primality certificate BST -/

inductive PBST
  | leaf
  | node (p g : ℕ) (fs : List (ℕ × ℕ)) (l r : PBST)

def pbstContains : PBST → ℕ → Bool
  | PBST.leaf, _ => false
  | PBST.node p _ _ l r, x =>
      if x < p then pbstContains l x
      else if p < x then pbstContains r x
      else true

def checkPrattEntry (root : PBST) (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  (p == 2) ||
    ((2 < p) && (p < 2 ^ 60) &&
      (prodList fs == p - 1) &&
      (modPow g (p - 1) p == 1) &&
      fs.all (fun qe =>
        (qe.1 < p) && pbstContains root qe.1 && (modPow g ((p - 1) / qe.1) p != 1)))

def checkPrattTree (root : PBST) : PBST → Bool
  | PBST.leaf => true
  | PBST.node p g fs l r =>
      checkPrattEntry root p g fs && checkPrattTree root l && checkPrattTree root r

private lemma checkPrattTree_entry {root : PBST} :
    ∀ {sub : PBST}, checkPrattTree root sub = true → ∀ {p : ℕ},
      pbstContains sub p = true → ∃ g fs, checkPrattEntry root p g fs = true
  | PBST.leaf, _, _, hmem => by simp [pbstContains] at hmem
  | PBST.node p0 g0 fs0 l r, hchk, p, hmem => by
      simp only [checkPrattTree, Bool.and_eq_true] at hchk
      simp only [pbstContains] at hmem
      split_ifs at hmem with h1 h2
      · exact checkPrattTree_entry hchk.1.2 hmem
      · exact checkPrattTree_entry hchk.2 hmem
      · have heq : p = p0 := by omega
        subst heq
        exact ⟨g0, fs0, hchk.1.1⟩

lemma checkPrattTree_sound {root : PBST} (hchk : checkPrattTree root root = true) :
    ∀ p : ℕ, pbstContains root p = true → p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hmem
      obtain ⟨g, fs, hentry⟩ := checkPrattTree_entry hchk hmem
      simp only [checkPrattEntry, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hentry
      rcases hentry with rfl | ⟨⟨⟨⟨⟨hp2, hp60⟩, hprod⟩, hfermat⟩, hfs⟩⟩
      · exact Nat.prime_two
      · have hp1 : 1 < p := by omega
        have hp_lt1 : p - 1 < 2 ^ 60 := by omega
        have hfs_prime : ∀ pe ∈ fs, pe.1.Prime := by
          intro pe hpe
          have hitem := hfs pe hpe
          exact ih pe.1 hitem.1.1 hitem.1.2
        have hg_pow : (g : ZMod p) ^ (p - 1) = 1 := by
          have hmod1 : g ^ (p - 1) % p = 1 := by
            rw [← modPow_spec hp_lt1]; exact hfermat
          have hcast' : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
            rw [ZMod.natCast_eq_natCast_iff']
            simpa [Nat.mod_eq_of_lt hp1] using hmod1
          simpa using hcast'
        refine lucas_primality p (g : ZMod p) hg_pow ?_
        intro q hq hqdvd
        have hqdvd' : q ∣ prodList fs := hprod ▸ hqdvd
        obtain ⟨e, hqe⟩ := mem_of_prime_dvd_prodList fs hfs_prime hq hqdvd'
        have hitem := hfs (q, e) hqe
        have hdiv_lt : (p - 1) / q < 2 ^ 60 :=
          lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hp_lt1
        have hne1 : g ^ ((p - 1) / q) % p ≠ 1 := by
          rw [← modPow_spec hdiv_lt]; exact hitem.2
        intro hcast1
        rw [← Nat.cast_pow] at hcast1
        have hcast' : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa using hcast1
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1] at hcast'
        exact hne1 hcast'

/-! ## Trajectory certificate BST -/

inductive NBST
  | leaf
  | node (k depth : ℕ) (fs : List (ℕ × ℕ)) (nextOpt : Option ℕ) (l r : NBST)

def nbstLookup : NBST → ℕ → Option ℕ
  | NBST.leaf, _ => none
  | NBST.node k depth _ _ l r, x =>
      if x < k then nbstLookup l x
      else if k < x then nbstLookup r x
      else some depth

def checkNodeEntry (pRoot : PBST) (nRoot : NBST) (k depth : ℕ)
    (fs : List (ℕ × ℕ)) (nextOpt : Option ℕ) : Bool :=
  (0 < k) && (k < 10 ^ 22) &&
    (prodList fs == k) &&
    fs.all (fun pe => pbstContains pRoot pe.1) &&
    match nextOpt with
    | none => (depth == 0) && (succsList k fs).isEmpty
    | some k' =>
        (0 < depth) &&
        (minList (succsList k fs) == some k') &&
        (nbstLookup nRoot k' == some (depth - 1))

def checkNodeTree (pRoot : PBST) (nRoot : NBST) : NBST → Bool
  | NBST.leaf => true
  | NBST.node k depth fs nextOpt l r =>
      checkNodeEntry pRoot nRoot k depth fs nextOpt &&
      checkNodeTree pRoot nRoot l &&
      checkNodeTree pRoot nRoot r

private lemma checkNodeTree_entry {pRoot : PBST} {nRoot : NBST} :
    ∀ {sub : NBST}, checkNodeTree pRoot nRoot sub = true → ∀ {k depth : ℕ},
      nbstLookup sub k = some depth → ∃ fs nextOpt, checkNodeEntry pRoot nRoot k depth fs nextOpt = true
  | NBST.leaf, _, _, _, hlu => by simp [nbstLookup] at hlu
  | NBST.node k0 d0 fs0 no0 l r, hchk, k, depth, hlu => by
      simp only [checkNodeTree, Bool.and_eq_true] at hchk
      simp only [nbstLookup] at hlu
      split_ifs at hlu with h1 h2
      · exact checkNodeTree_entry hchk.1.2 hlu
      · exact checkNodeTree_entry hchk.2 hlu
      · simp only [Option.some.injEq] at hlu
        have hk : k = k0 := by omega
        subst hk; subst hlu
        exact ⟨fs0, no0, hchk.1.1⟩

lemma checkNodeTree_sound {pRoot : PBST} {nRoot : NBST}
    (hp : checkPrattTree pRoot pRoot = true)
    (hn : checkNodeTree pRoot nRoot nRoot = true) :
    ∀ depth k : ℕ, nbstLookup nRoot k = some depth → ∃ m : ℕ, succs (step^[m] k) = ∅ := by
  intro depth
  induction depth using Nat.strong_induction_on with
  | h depth ih =>
      intro k hlu
      obtain ⟨fs, nextOpt, hentry⟩ := checkNodeTree_entry hn hlu
      simp only [checkNodeEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hentry
      rcases hentry with ⟨⟨⟨⟨hk0, hkB⟩, hprod⟩, hfs⟩, hrest⟩
      have hpr : ∀ pe ∈ fs, pe.1.Prime :=
        fun pe hpe => checkPrattTree_sound hp pe.1 (hfs pe hpe)
      have hfin : (succsList k fs).toFinset = succs k :=
        toFinset_succsList hk0 hkB hprod hpr
      cases nextOpt with
      | none =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hrest
          refine ⟨0, ?_⟩
          simp only [Function.iterate_zero, id_eq]
          rw [← hfin, hrest.2]
          simp
      | some k' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
          have hd_pos : 0 < depth := hrest.1.1
          have hstep : step k = k' := minList_some_step hfin hrest.1.2
          obtain ⟨m', hm'⟩ := ih (depth - 1) (Nat.sub_lt hd_pos Nat.one_pos) k' hrest.2
          refine ⟨m' + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep]
          exact hm'

/-! ## Certificate data and chunked kernel checks -/

private def pSub0 : PBST :=
  PBST.node 149 2 [(2, 2), (37, 1)] (PBST.node 61 2 [(2, 2), (3, 1), (5, 1)] (PBST.node 23 5 [(2, 1), (11, 1)] (PBST.node 11 2 [(2, 1), (5, 1)] (PBST.node 5 2 [(2, 2)] (PBST.node 3 2 [(2, 1)] (PBST.node 2 0 [] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 7 3 [(2, 1), (3, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 17 3 [(2, 4)] (PBST.node 13 2 [(2, 2), (3, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 19 2 [(2, 1), (3, 2)] (PBST.leaf) (PBST.leaf)))) (PBST.node 43 3 [(2, 1), (3, 1), (7, 1)] (PBST.node 37 2 [(2, 2), (3, 2)] (PBST.node 31 3 [(2, 1), (3, 1), (5, 1)] (PBST.node 29 2 [(2, 2), (7, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 41 6 [(2, 3), (5, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 53 2 [(2, 2), (13, 1)] (PBST.node 47 5 [(2, 1), (23, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 59 2 [(2, 1), (29, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 103 5 [(2, 1), (3, 1), (17, 1)] (PBST.node 83 2 [(2, 1), (41, 1)] (PBST.node 73 5 [(2, 3), (3, 2)] (PBST.node 71 7 [(2, 1), (5, 1), (7, 1)] (PBST.node 67 2 [(2, 1), (3, 1), (11, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 79 3 [(2, 1), (3, 1), (13, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 97 5 [(2, 5), (3, 1)] (PBST.node 89 3 [(2, 3), (11, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 101 2 [(2, 2), (5, 2)] (PBST.leaf) (PBST.leaf)))) (PBST.node 127 3 [(2, 1), (3, 2), (7, 1)] (PBST.node 109 6 [(2, 2), (3, 3)] (PBST.node 107 2 [(2, 1), (53, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 113 3 [(2, 4), (7, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 137 3 [(2, 3), (17, 1)] (PBST.node 131 2 [(2, 1), (5, 1), (13, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 139 2 [(2, 1), (3, 1), (23, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 239 7 [(2, 1), (7, 1), (17, 1)] (PBST.node 193 5 [(2, 6), (3, 1)] (PBST.node 173 2 [(2, 2), (43, 1)] (PBST.node 163 2 [(2, 1), (3, 4)] (PBST.node 157 5 [(2, 2), (3, 1), (13, 1)] (PBST.node 151 6 [(2, 1), (3, 1), (5, 2)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 167 5 [(2, 1), (83, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 181 2 [(2, 2), (3, 2), (5, 1)] (PBST.node 179 2 [(2, 1), (89, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 191 19 [(2, 1), (5, 1), (19, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 223 3 [(2, 1), (3, 1), (37, 1)] (PBST.node 199 3 [(2, 1), (3, 2), (11, 1)] (PBST.node 197 2 [(2, 2), (7, 2)] (PBST.leaf) (PBST.leaf)) (PBST.node 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 229 6 [(2, 2), (3, 1), (19, 1)] (PBST.node 227 2 [(2, 1), (113, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 233 3 [(2, 3), (29, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 283 3 [(2, 1), (3, 1), (47, 1)] (PBST.node 269 2 [(2, 2), (67, 1)] (PBST.node 257 3 [(2, 8)] (PBST.node 251 6 [(2, 1), (5, 3)] (PBST.node 241 7 [(2, 4), (3, 1), (5, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 263 5 [(2, 1), (131, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 277 5 [(2, 2), (3, 1), (23, 1)] (PBST.node 271 6 [(2, 1), (3, 3), (5, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 281 3 [(2, 3), (5, 1), (7, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 313 10 [(2, 3), (3, 1), (13, 1)] (PBST.node 307 5 [(2, 1), (3, 2), (17, 1)] (PBST.node 293 2 [(2, 2), (73, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 311 17 [(2, 1), (5, 1), (31, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (PBST.node 317 2 [(2, 2), (79, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 337 10 [(2, 4), (3, 1), (7, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub1 : PBST :=
  PBST.node 641 3 [(2, 7), (5, 1)] (PBST.node 479 13 [(2, 1), (239, 1)] (PBST.node 409 21 [(2, 3), (3, 1), (17, 1)] (PBST.node 373 2 [(2, 2), (3, 1), (31, 1)] (PBST.node 359 7 [(2, 1), (179, 1)] (PBST.node 353 3 [(2, 5), (11, 1)] (PBST.node 349 2 [(2, 2), (3, 1), (29, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 367 6 [(2, 1), (3, 1), (61, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 383 5 [(2, 1), (191, 1)] (PBST.node 379 2 [(2, 1), (3, 3), (7, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 397 5 [(2, 2), (3, 2), (11, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 439 15 [(2, 1), (3, 1), (73, 1)] (PBST.node 431 7 [(2, 1), (5, 1), (43, 1)] (PBST.node 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 433 5 [(2, 4), (3, 3)] (PBST.leaf) (PBST.leaf))) (PBST.node 449 3 [(2, 6), (7, 1)] (PBST.node 443 2 [(2, 1), (13, 1), (17, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 457 13 [(2, 3), (3, 1), (19, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (PBST.node 541 2 [(2, 2), (3, 3), (5, 1)] (PBST.node 509 2 [(2, 2), (127, 1)] (PBST.node 491 2 [(2, 1), (5, 1), (7, 2)] (PBST.node 487 3 [(2, 1), (3, 5)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 523 2 [(2, 1), (3, 2), (29, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 563 2 [(2, 1), (281, 1)] (PBST.node 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 569 3 [(2, 3), (71, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 613 2 [(2, 2), (3, 2), (17, 1)] (PBST.node 599 7 [(2, 1), (13, 1), (23, 1)] (PBST.node 577 5 [(2, 6), (3, 2)] (PBST.leaf) (PBST.leaf)) (PBST.node 607 3 [(2, 1), (3, 1), (101, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 619 2 [(2, 1), (3, 1), (103, 1)] (PBST.node 617 3 [(2, 3), (7, 1), (11, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 827 2 [(2, 1), (7, 1), (59, 1)] (PBST.node 743 5 [(2, 1), (7, 1), (53, 1)] (PBST.node 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] (PBST.node 659 2 [(2, 1), (7, 1), (47, 1)] (PBST.node 653 2 [(2, 2), (163, 1)] (PBST.node 647 5 [(2, 1), (17, 1), (19, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 683 5 [(2, 1), (11, 1), (31, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 719 11 [(2, 1), (359, 1)] (PBST.node 709 2 [(2, 2), (3, 1), (59, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 739 3 [(2, 1), (3, 2), (41, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 797 2 [(2, 2), (199, 1)] (PBST.node 773 2 [(2, 2), (193, 1)] (PBST.node 761 6 [(2, 3), (5, 1), (19, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 787 2 [(2, 1), (3, 1), (131, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 821 2 [(2, 2), (5, 1), (41, 1)] (PBST.node 809 3 [(2, 3), (101, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 823 3 [(2, 1), (3, 1), (137, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] (PBST.node 907 2 [(2, 1), (3, 1), (151, 1)] (PBST.node 881 3 [(2, 4), (5, 1), (11, 1)] (PBST.node 863 5 [(2, 1), (431, 1)] (PBST.node 853 2 [(2, 2), (3, 1), (71, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 887 5 [(2, 1), (443, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 947 2 [(2, 1), (11, 1), (43, 1)] (PBST.node 919 7 [(2, 1), (3, 3), (17, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 953 3 [(2, 3), (7, 1), (17, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] (PBST.node 1013 3 [(2, 2), (11, 1), (23, 1)] (PBST.node 1009 11 [(2, 4), (3, 2), (7, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1019 2 [(2, 1), (509, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1033 5 [(2, 3), (3, 1), (43, 1)] (PBST.node 1031 14 [(2, 1), (5, 1), (103, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1039 3 [(2, 1), (3, 1), (173, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub2 : PBST :=
  PBST.node 1609 7 [(2, 3), (3, 1), (67, 1)] (PBST.node 1289 6 [(2, 3), (7, 1), (23, 1)] (PBST.node 1213 2 [(2, 2), (3, 1), (101, 1)] (PBST.node 1091 2 [(2, 1), (5, 1), (109, 1)] (PBST.node 1069 6 [(2, 2), (3, 1), (89, 1)] (PBST.node 1063 3 [(2, 1), (3, 2), (59, 1)] (PBST.node 1061 2 [(2, 2), (5, 1), (53, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 1087 3 [(2, 1), (3, 1), (181, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1097 3 [(2, 3), (137, 1)] (PBST.node 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1109 2 [(2, 2), (277, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 1249 7 [(2, 5), (3, 1), (13, 1)] (PBST.node 1223 5 [(2, 1), (13, 1), (47, 1)] (PBST.node 1217 3 [(2, 6), (19, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1279 3 [(2, 1), (3, 2), (71, 1)] (PBST.node 1277 2 [(2, 2), (11, 1), (29, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1283 2 [(2, 1), (641, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 1433 3 [(2, 3), (179, 1)] (PBST.node 1373 2 [(2, 2), (7, 3)] (PBST.node 1319 13 [(2, 1), (659, 1)] (PBST.node 1301 2 [(2, 2), (5, 2), (13, 1)] (PBST.node 1297 10 [(2, 4), (3, 4)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1427 2 [(2, 1), (23, 1), (31, 1)] (PBST.node 1399 13 [(2, 1), (3, 1), (233, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 1553 3 [(2, 4), (97, 1)] (PBST.node 1489 14 [(2, 4), (3, 1), (31, 1)] (PBST.node 1451 2 [(2, 1), (5, 2), (29, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1499 2 [(2, 1), (7, 1), (107, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1583 5 [(2, 1), (7, 1), (113, 1)] (PBST.node 1559 19 [(2, 1), (19, 1), (41, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1607 5 [(2, 1), (11, 1), (73, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 2131 2 [(2, 1), (3, 1), (5, 1), (71, 1)] (PBST.node 1901 2 [(2, 2), (5, 2), (19, 1)] (PBST.node 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)] (PBST.node 1669 2 [(2, 2), (3, 1), (139, 1)] (PBST.node 1621 2 [(2, 2), (3, 4), (5, 1)] (PBST.node 1613 3 [(2, 2), (13, 1), (31, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 1721 3 [(2, 3), (5, 1), (43, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1777 5 [(2, 4), (3, 1), (37, 1)] (PBST.node 1753 7 [(2, 3), (3, 1), (73, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1801 11 [(2, 3), (3, 2), (5, 2)] (PBST.leaf) (PBST.leaf)))) (PBST.node 2053 2 [(2, 2), (3, 3), (19, 1)] (PBST.node 1993 5 [(2, 3), (3, 1), (83, 1)] (PBST.node 1973 2 [(2, 2), (17, 1), (29, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2017 5 [(2, 5), (3, 2), (7, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 2083 2 [(2, 1), (3, 1), (347, 1)] (PBST.node 2069 2 [(2, 2), (11, 1), (47, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2089 7 [(2, 3), (3, 2), (29, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 2447 5 [(2, 1), (1223, 1)] (PBST.node 2293 2 [(2, 2), (3, 1), (191, 1)] (PBST.node 2251 7 [(2, 1), (3, 2), (5, 3)] (PBST.node 2203 5 [(2, 1), (3, 1), (367, 1)] (PBST.node 2153 3 [(2, 3), (269, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 2339 2 [(2, 1), (7, 1), (167, 1)] (PBST.node 2309 2 [(2, 2), (577, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2437 2 [(2, 2), (3, 1), (7, 1), (29, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 2593 7 [(2, 5), (3, 4)] (PBST.node 2549 2 [(2, 2), (7, 2), (13, 1)] (PBST.node 2477 2 [(2, 2), (619, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2591 7 [(2, 1), (5, 1), (7, 1), (37, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 2657 3 [(2, 5), (83, 1)] (PBST.node 2609 3 [(2, 4), (163, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2711 7 [(2, 1), (5, 1), (271, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub3 : PBST :=
  PBST.node 4337 3 [(2, 4), (271, 1)] (PBST.node 3517 2 [(2, 2), (3, 1), (293, 1)] (PBST.node 3137 3 [(2, 6), (7, 2)] (PBST.node 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] (PBST.node 2957 2 [(2, 2), (739, 1)] (PBST.node 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)] (PBST.node 2917 5 [(2, 2), (3, 6)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 3001 14 [(2, 3), (3, 1), (5, 3)] (PBST.leaf) (PBST.leaf))) (PBST.node 3083 2 [(2, 1), (23, 1), (67, 1)] (PBST.node 3079 6 [(2, 1), (3, 4), (19, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3109 6 [(2, 2), (3, 1), (7, 1), (37, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 3457 7 [(2, 7), (3, 3)] (PBST.node 3313 10 [(2, 4), (3, 2), (23, 1)] (PBST.node 3299 2 [(2, 1), (17, 1), (97, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3371 2 [(2, 1), (5, 1), (337, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 3491 2 [(2, 1), (5, 1), (349, 1)] (PBST.node 3461 2 [(2, 2), (5, 1), (173, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3499 2 [(2, 1), (3, 1), (11, 1), (53, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 3881 13 [(2, 3), (5, 1), (97, 1)] (PBST.node 3769 7 [(2, 3), (3, 1), (157, 1)] (PBST.node 3673 5 [(2, 3), (3, 3), (17, 1)] (PBST.node 3583 3 [(2, 1), (3, 2), (199, 1)] (PBST.node 3547 2 [(2, 1), (3, 2), (197, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 3677 2 [(2, 2), (919, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 3803 2 [(2, 1), (1901, 1)] (PBST.node 3793 5 [(2, 4), (3, 1), (79, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3853 2 [(2, 2), (3, 2), (107, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 3943 3 [(2, 1), (3, 3), (73, 1)] (PBST.node 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)] (PBST.node 3907 2 [(2, 1), (3, 2), (7, 1), (31, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3923 2 [(2, 1), (37, 1), (53, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 4001 3 [(2, 5), (5, 3)] (PBST.node 3947 2 [(2, 1), (1973, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 4139 2 [(2, 1), (2069, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 5843 2 [(2, 1), (23, 1), (127, 1)] (PBST.node 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)] (PBST.node 4831 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)] (PBST.node 4691 2 [(2, 1), (5, 1), (7, 1), (67, 1)] (PBST.node 4657 15 [(2, 4), (3, 1), (97, 1)] (PBST.node 4567 3 [(2, 1), (3, 1), (761, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 4793 3 [(2, 3), (599, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 4969 11 [(2, 3), (3, 3), (23, 1)] (PBST.node 4871 11 [(2, 1), (5, 1), (487, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 4987 2 [(2, 1), (3, 2), (277, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 5323 5 [(2, 1), (3, 1), (887, 1)] (PBST.node 5167 6 [(2, 1), (3, 2), (7, 1), (41, 1)] (PBST.node 5147 2 [(2, 1), (31, 1), (83, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 5231 7 [(2, 1), (5, 1), (523, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)] (PBST.node 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 5581 6 [(2, 2), (3, 2), (5, 1), (31, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 6829 2 [(2, 2), (3, 1), (569, 1)] (PBST.node 6337 10 [(2, 6), (3, 2), (11, 1)] (PBST.node 6221 3 [(2, 2), (5, 1), (311, 1)] (PBST.node 6053 2 [(2, 2), (17, 1), (89, 1)] (PBST.node 5903 5 [(2, 1), (13, 1), (227, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 6271 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 6679 7 [(2, 1), (3, 2), (7, 1), (53, 1)] (PBST.node 6607 3 [(2, 1), (3, 2), (367, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 6733 2 [(2, 2), (3, 2), (11, 1), (17, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 7177 10 [(2, 3), (3, 1), (13, 1), (23, 1)] (PBST.node 6959 7 [(2, 1), (7, 2), (71, 1)] (PBST.node 6841 22 [(2, 3), (3, 2), (5, 1), (19, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 7109 2 [(2, 2), (1777, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 7393 5 [(2, 5), (3, 1), (7, 1), (11, 1)] (PBST.node 7211 2 [(2, 1), (5, 1), (7, 1), (103, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 7417 5 [(2, 3), (3, 2), (103, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub4 : PBST :=
  PBST.node 15073 5 [(2, 5), (3, 1), (157, 1)] (PBST.node 11093 2 [(2, 2), (47, 1), (59, 1)] (PBST.node 9601 13 [(2, 7), (3, 1), (5, 2)] (PBST.node 8693 2 [(2, 2), (41, 1), (53, 1)] (PBST.node 8101 6 [(2, 2), (3, 4), (5, 2)] (PBST.node 8017 5 [(2, 4), (3, 1), (167, 1)] (PBST.node 7823 5 [(2, 1), (3911, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 8293 2 [(2, 2), (3, 1), (691, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 9277 5 [(2, 2), (3, 1), (773, 1)] (PBST.node 8867 2 [(2, 1), (11, 1), (13, 1), (31, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 9473 3 [(2, 8), (37, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 9689 3 [(2, 3), (7, 1), (173, 1)] (PBST.node 9631 3 [(2, 1), (3, 2), (5, 1), (107, 1)] (PBST.node 9623 5 [(2, 1), (17, 1), (283, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 9679 3 [(2, 1), (3, 1), (1613, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 10271 7 [(2, 1), (5, 1), (13, 1), (79, 1)] (PBST.node 10151 7 [(2, 1), (5, 2), (7, 1), (29, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 10313 3 [(2, 3), (1289, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 14029 6 [(2, 2), (3, 1), (7, 1), (167, 1)] (PBST.node 12671 14 [(2, 1), (5, 1), (7, 1), (181, 1)] (PBST.node 11909 2 [(2, 2), (13, 1), (229, 1)] (PBST.node 11783 5 [(2, 1), (43, 1), (137, 1)] (PBST.node 11593 5 [(2, 3), (3, 2), (7, 1), (23, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 12107 2 [(2, 1), (6053, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 13093 6 [(2, 2), (3, 1), (1091, 1)] (PBST.node 12799 13 [(2, 1), (3, 4), (79, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 13613 2 [(2, 2), (41, 1), (83, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 14717 2 [(2, 2), (13, 1), (283, 1)] (PBST.node 14447 5 [(2, 1), (31, 1), (233, 1)] (PBST.node 14341 2 [(2, 2), (3, 1), (5, 1), (239, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 14713 5 [(2, 3), (3, 1), (613, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 14869 2 [(2, 2), (3, 2), (7, 1), (59, 1)] (PBST.node 14813 2 [(2, 2), (7, 1), (23, 2)] (PBST.leaf) (PBST.leaf)) (PBST.node 14897 3 [(2, 4), (7, 2), (19, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 21751 3 [(2, 1), (3, 1), (5, 3), (29, 1)] (PBST.node 19559 13 [(2, 1), (7, 1), (11, 1), (127, 1)] (PBST.node 16787 2 [(2, 1), (7, 1), (11, 1), (109, 1)] (PBST.node 15647 5 [(2, 1), (7823, 1)] (PBST.node 15173 2 [(2, 2), (3793, 1)] (PBST.node 15107 2 [(2, 1), (7, 1), (13, 1), (83, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 16691 6 [(2, 1), (5, 1), (1669, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 17923 2 [(2, 1), (3, 1), (29, 1), (103, 1)] (PBST.node 17047 3 [(2, 1), (3, 2), (947, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 18269 2 [(2, 2), (4567, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 20681 3 [(2, 3), (5, 1), (11, 1), (47, 1)] (PBST.node 19949 2 [(2, 2), (4987, 1)] (PBST.node 19603 2 [(2, 1), (3, 4), (11, 2)] (PBST.leaf) (PBST.leaf)) (PBST.node 20149 2 [(2, 2), (3, 1), (23, 1), (73, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 21319 14 [(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)] (PBST.node 20753 3 [(2, 4), (1297, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 21577 5 [(2, 3), (3, 1), (29, 1), (31, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 25999 7 [(2, 1), (3, 1), (7, 1), (619, 1)] (PBST.node 23917 2 [(2, 2), (3, 1), (1993, 1)] (PBST.node 23311 3 [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)] (PBST.node 22073 3 [(2, 3), (31, 1), (89, 1)] (PBST.node 21893 2 [(2, 2), (13, 1), (421, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 23567 5 [(2, 1), (11783, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 25097 3 [(2, 3), (3137, 1)] (PBST.node 24281 3 [(2, 3), (5, 1), (607, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 25261 7 [(2, 2), (3, 1), (5, 1), (421, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 30347 2 [(2, 1), (15173, 1)] (PBST.node 28859 2 [(2, 1), (47, 1), (307, 1)] (PBST.node 26267 2 [(2, 1), (23, 1), (571, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 29021 2 [(2, 2), (5, 1), (1451, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 31643 2 [(2, 1), (13, 1), (1217, 1)] (PBST.node 30977 3 [(2, 8), (11, 2)] (PBST.leaf) (PBST.leaf)) (PBST.node 32587 2 [(2, 1), (3, 1), (5431, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub5 : PBST :=
  PBST.node 76103 5 [(2, 1), (13, 1), (2927, 1)] (PBST.node 43963 12 [(2, 1), (3, 1), (17, 1), (431, 1)] (PBST.node 39119 11 [(2, 1), (19559, 1)] (PBST.node 36541 10 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)] (PBST.node 35171 2 [(2, 1), (5, 1), (3517, 1)] (PBST.node 33493 2 [(2, 2), (3, 1), (2791, 1)] (PBST.node 33359 7 [(2, 1), (13, 1), (1283, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 35831 11 [(2, 1), (5, 1), (3583, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 37273 5 [(2, 3), (3, 1), (1553, 1)] (PBST.node 36551 7 [(2, 1), (5, 2), (17, 1), (43, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 38651 2 [(2, 1), (5, 2), (773, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 41243 2 [(2, 1), (17, 1), (1213, 1)] (PBST.node 40351 3 [(2, 1), (3, 1), (5, 2), (269, 1)] (PBST.node 40099 3 [(2, 1), (3, 1), (41, 1), (163, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 40507 2 [(2, 1), (3, 1), (43, 1), (157, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 41851 15 [(2, 1), (3, 3), (5, 2), (31, 1)] (PBST.node 41849 3 [(2, 3), (5231, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 43951 6 [(2, 1), (3, 1), (5, 2), (293, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 55313 3 [(2, 4), (3457, 1)] (PBST.node 50821 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 2)] (PBST.node 49193 3 [(2, 3), (11, 1), (13, 1), (43, 1)] (PBST.node 46187 2 [(2, 1), (7, 1), (3299, 1)] (PBST.node 45053 2 [(2, 2), (7, 1), (1609, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 49523 2 [(2, 1), (11, 1), (2251, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 51479 7 [(2, 1), (7, 1), (3677, 1)] (PBST.node 51137 3 [(2, 6), (17, 1), (47, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 53377 5 [(2, 7), (3, 1), (139, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 67103 5 [(2, 1), (7, 1), (4793, 1)] (PBST.node 57529 7 [(2, 3), (3, 2), (17, 1), (47, 1)] (PBST.node 55673 3 [(2, 3), (6959, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 57973 5 [(2, 2), (3, 1), (4831, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 71663 5 [(2, 1), (35831, 1)] (PBST.node 69371 2 [(2, 1), (5, 1), (7, 1), (991, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 75277 2 [(2, 2), (3, 3), (17, 1), (41, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 147089 3 [(2, 4), (29, 1), (317, 1)] (PBST.node 114833 3 [(2, 4), (7177, 1)] (PBST.node 81967 5 [(2, 1), (3, 1), (19, 1), (719, 1)] (PBST.node 79087 3 [(2, 1), (3, 1), (7, 2), (269, 1)] (PBST.node 77513 3 [(2, 3), (9689, 1)] (PBST.node 76831 29 [(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 81677 3 [(2, 2), (7, 1), (2917, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 89909 2 [(2, 2), (7, 1), (13, 2), (19, 1)] (PBST.node 85513 5 [(2, 3), (3, 1), (7, 1), (509, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 96353 3 [(2, 5), (3011, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 137413 2 [(2, 2), (3, 2), (11, 1), (347, 1)] (PBST.node 128099 2 [(2, 1), (19, 1), (3371, 1)] (PBST.node 118669 2 [(2, 2), (3, 1), (11, 1), (29, 1), (31, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 132439 3 [(2, 1), (3, 1), (22073, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 144569 3 [(2, 3), (17, 1), (1063, 1)] (PBST.node 139571 2 [(2, 1), (5, 1), (17, 1), (821, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 147029 2 [(2, 2), (7, 1), (59, 1), (89, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 185089 19 [(2, 8), (3, 1), (241, 1)] (PBST.node 160201 7 [(2, 3), (3, 2), (5, 2), (89, 1)] (PBST.node 150193 5 [(2, 4), (3, 2), (7, 1), (149, 1)] (PBST.node 148123 2 [(2, 1), (3, 3), (13, 1), (211, 1)] (PBST.node 148091 2 [(2, 1), (5, 1), (59, 1), (251, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 151241 7 [(2, 3), (5, 1), (19, 1), (199, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 170767 3 [(2, 1), (3, 2), (53, 1), (179, 1)] (PBST.node 169607 5 [(2, 1), (137, 1), (619, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 175853 2 [(2, 2), (43963, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 220933 5 [(2, 2), (3, 2), (17, 1), (19, 2)] (PBST.node 201491 2 [(2, 1), (5, 1), (20149, 1)] (PBST.node 198761 3 [(2, 3), (5, 1), (4969, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 211501 2 [(2, 2), (3, 2), (5, 3), (47, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 252877 2 [(2, 2), (3, 1), (13, 1), (1621, 1)] (PBST.node 245177 3 [(2, 3), (19, 1), (1613, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 253919 7 [(2, 1), (7, 2), (2591, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub6 : PBST :=
  PBST.node 672169 17 [(2, 3), (3, 1), (7, 1), (4001, 1)] (PBST.node 423413 2 [(2, 2), (11, 1), (9623, 1)] (PBST.node 346961 6 [(2, 4), (5, 1), (4337, 1)] (PBST.node 306847 3 [(2, 1), (3, 2), (17047, 1)] (PBST.node 299393 3 [(2, 7), (2339, 1)] (PBST.node 287333 2 [(2, 2), (29, 1), (2477, 1)] (PBST.node 279143 5 [(2, 1), (139571, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 299941 10 [(2, 2), (3, 1), (5, 1), (4999, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 334793 3 [(2, 3), (41849, 1)] (PBST.node 327869 2 [(2, 2), (81967, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 341749 2 [(2, 2), (3, 2), (11, 1), (863, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 393919 3 [(2, 1), (3, 1), (7, 1), (83, 1), (113, 1)] (PBST.node 382729 11 [(2, 3), (3, 1), (37, 1), (431, 1)] (PBST.node 367739 2 [(2, 1), (7, 1), (26267, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 392389 2 [(2, 2), (3, 1), (19, 1), (1721, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 408197 2 [(2, 2), (19, 1), (41, 1), (131, 1)] (PBST.node 403511 11 [(2, 1), (5, 1), (40351, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 422689 26 [(2, 5), (3, 1), (7, 1), (17, 1), (37, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 558287 5 [(2, 1), (279143, 1)] (PBST.node 450761 3 [(2, 3), (5, 1), (59, 1), (191, 1)] (PBST.node 434237 2 [(2, 2), (11, 1), (71, 1), (139, 1)] (PBST.node 433967 5 [(2, 1), (13, 1), (16691, 1)] (PBST.node 433679 7 [(2, 1), (7, 1), (30977, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 436357 2 [(2, 2), (3, 2), (17, 1), (23, 1), (31, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 477359 7 [(2, 1), (7, 2), (4871, 1)] (PBST.node 460987 2 [(2, 1), (3, 1), (76831, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 552059 6 [(2, 1), (13, 1), (17, 1), (1249, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 628561 7 [(2, 4), (3, 4), (5, 1), (97, 1)] (PBST.node 574667 2 [(2, 1), (287333, 1)] (PBST.node 558541 2 [(2, 2), (3, 2), (5, 1), (29, 1), (107, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 598987 2 [(2, 1), (3, 2), (107, 1), (311, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 657661 2 [(2, 2), (3, 1), (5, 1), (97, 1), (113, 1)] (PBST.node 635197 2 [(2, 2), (3, 1), (43, 1), (1231, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 667801 11 [(2, 3), (3, 2), (5, 2), (7, 1), (53, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 1610813 2 [(2, 2), (7, 1), (57529, 1)] (PBST.node 1104119 7 [(2, 1), (552059, 1)] (PBST.node 799993 11 [(2, 3), (3, 2), (41, 1), (271, 1)] (PBST.node 735479 23 [(2, 1), (367739, 1)] (PBST.node 721783 5 [(2, 1), (3, 2), (40099, 1)] (PBST.node 710327 5 [(2, 1), (29, 1), (37, 1), (331, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 776201 6 [(2, 3), (5, 2), (3881, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 977611 2 [(2, 1), (3, 1), (5, 1), (32587, 1)] (PBST.node 965401 31 [(2, 3), (3, 1), (5, 2), (1609, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1037273 3 [(2, 3), (17, 1), (29, 1), (263, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 1319023 3 [(2, 1), (3, 2), (127, 1), (577, 1)] (PBST.node 1265393 3 [(2, 4), (79087, 1)] (PBST.node 1236229 2 [(2, 2), (3, 1), (7, 1), (14717, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1266157 2 [(2, 2), (3, 2), (35171, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1415779 2 [(2, 1), (3, 1), (7, 1), (13, 1), (2593, 1)] (PBST.node 1366997 2 [(2, 2), (341749, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1602011 2 [(2, 1), (5, 1), (160201, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 3258707 5 [(2, 1), (11, 1), (148123, 1)] (PBST.node 2332061 3 [(2, 2), (5, 1), (17, 1), (19, 3)] (PBST.node 1970359 6 [(2, 1), (3, 1), (13, 1), (25261, 1)] (PBST.node 1924081 21 [(2, 4), (3, 1), (5, 1), (8017, 1)] (PBST.node 1874111 7 [(2, 1), (5, 1), (7, 1), (41, 1), (653, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 2121907 2 [(2, 1), (3, 1), (17, 1), (71, 1), (293, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 2704567 3 [(2, 1), (3, 1), (450761, 1)] (PBST.node 2401159 3 [(2, 1), (3, 1), (157, 1), (2549, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3069551 7 [(2, 1), (5, 2), (11, 1), (5581, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 3941183 5 [(2, 1), (7, 1), (197, 1), (1429, 1)] (PBST.node 3708293 2 [(2, 2), (7, 1), (132439, 1)] (PBST.node 3439697 3 [(2, 4), (13, 1), (23, 1), (719, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 3939191 7 [(2, 1), (5, 1), (393919, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 4629431 7 [(2, 1), (5, 1), (13, 1), (149, 1), (239, 1)] (PBST.node 4185703 3 [(2, 1), (3, 3), (77513, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 4793077 2 [(2, 2), (3, 2), (211, 1), (631, 1)] (PBST.leaf) (PBST.leaf))))))

private def pSub7 : PBST :=
  PBST.node 338757781 2 [(2, 2), (3, 1), (5, 1), (379, 1), (14897, 1)] (PBST.node 24786109 6 [(2, 2), (3, 3), (19, 1), (47, 1), (257, 1)] (PBST.node 10431647 5 [(2, 1), (19, 1), (274517, 1)] (PBST.node 7605853 2 [(2, 2), (3, 1), (19, 1), (33359, 1)] (PBST.node 6546689 3 [(2, 8), (107, 1), (239, 1)] (PBST.node 6320999 11 [(2, 1), (23, 1), (137413, 1)] (PBST.node 5147059 12 [(2, 1), (3, 1), (7, 3), (41, 1), (61, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 6721691 2 [(2, 1), (5, 1), (672169, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 9477233 3 [(2, 4), (41, 1), (14447, 1)] (PBST.node 7878383 5 [(2, 1), (3939191, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 10070189 2 [(2, 2), (17, 1), (148091, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 20363957 2 [(2, 2), (113, 1), (45053, 1)] (PBST.node 14690573 2 [(2, 2), (13, 1), (19, 1), (14869, 1)] (PBST.node 14353931 2 [(2, 1), (5, 1), (19, 1), (31, 1), (2437, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 17404033 5 [(2, 7), (3, 1), (61, 1), (743, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 21807901 7 [(2, 2), (3, 3), (5, 2), (41, 1), (197, 1)] (PBST.node 20830417 5 [(2, 4), (3, 1), (433967, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 24742943 5 [(2, 1), (7, 2), (61, 1), (4139, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 64737511 3 [(2, 1), (3, 1), (5, 1), (83, 1), (25999, 1)] (PBST.node 39959987 2 [(2, 1), (11, 1), (43, 1), (53, 1), (797, 1)] (PBST.node 36719927 5 [(2, 1), (61, 1), (491, 1), (613, 1)] (PBST.node 30423413 2 [(2, 2), (7605853, 1)] (PBST.node 25734881 3 [(2, 5), (5, 1), (41, 1), (3923, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 38161933 2 [(2, 2), (3, 1), (47, 1), (71, 1), (953, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 50337239 14 [(2, 1), (7, 1), (17, 1), (211501, 1)] (PBST.node 42449117 2 [(2, 2), (19, 1), (558541, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 55900357 2 [(2, 2), (3, 1), (19, 1), (245177, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 84672307 2 [(2, 1), (3, 2), (163, 1), (28859, 1)] (PBST.node 69409819 3 [(2, 1), (3, 3), (29, 1), (127, 1), (349, 1)] (PBST.node 65921353 5 [(2, 3), (3, 1), (7, 1), (392389, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 74210281 13 [(2, 3), (3, 1), (5, 1), (31, 1), (19949, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 130519847 5 [(2, 1), (17, 1), (47, 1), (81677, 1)] (PBST.node 85956691 2 [(2, 1), (3, 1), (5, 1), (383, 1), (7481, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 159216157 19 [(2, 2), (3, 2), (11, 2), (36551, 1)] (PBST.leaf) (PBST.leaf)))))) (PBST.node 21732264427 3 [(2, 1), (3, 1), (23, 1), (37, 3), (3109, 1)] (PBST.node 1014196517 3 [(2, 2), (19, 1), (907, 1), (14713, 1)] (PBST.node 642045737 3 [(2, 3), (23, 1), (191, 1), (18269, 1)] (PBST.node 418258559 11 [(2, 1), (827, 1), (252877, 1)] (PBST.node 381025691 2 [(2, 1), (5, 1), (73, 1), (79, 1), (6607, 1)] (PBST.node 374273689 7 [(2, 3), (3, 1), (269, 1), (57973, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 484454987 2 [(2, 1), (37, 1), (6546689, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 905791969 14 [(2, 5), (3, 2), (37, 1), (167, 1), (509, 1)] (PBST.node 726524137 5 [(2, 3), (3, 2), (13, 1), (776201, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 932820137 3 [(2, 3), (9631, 1), (12107, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 3852274423 37 [(2, 1), (3, 1), (642045737, 1)] (PBST.node 1435393103 5 [(2, 1), (11, 1), (13, 1), (541, 1), (9277, 1)] (PBST.node 1210977611 7 [(2, 1), (5, 1), (43, 1), (89, 1), (31643, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 1806091993 5 [(2, 3), (3, 4), (31, 1), (89909, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 7462748233 5 [(2, 3), (3, 2), (239, 1), (433679, 1)] (PBST.node 4689387793 7 [(2, 4), (3, 2), (41, 1), (227, 1), (3499, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 9367508141 2 [(2, 2), (5, 1), (1399, 1), (334793, 1)] (PBST.leaf) (PBST.leaf))))) (PBST.node 2065196793281 11 [(2, 6), (5, 1), (1021, 1), (6320999, 1)] (PBST.node 652352770217 5 [(2, 3), (7, 1), (41, 1), (5323, 1), (53377, 1)] (PBST.node 159439184963 2 [(2, 1), (17, 1), (4689387793, 1)] (PBST.node 50755370891 2 [(2, 1), (5, 1), (7, 1), (19, 1), (38161933, 1)] (PBST.node 33269991281 6 [(2, 4), (5, 1), (23, 1), (1427, 1), (12671, 1)] (PBST.leaf) (PBST.leaf)) (PBST.leaf)) (PBST.node 355508889271 7 [(2, 1), (3, 1), (5, 1), (14813, 1), (799993, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 1160260170551 11 [(2, 1), (5, 2), (13, 1), (41, 1), (103, 1), (422689, 1)] (PBST.node 772211439841 23 [(2, 5), (3, 1), (5, 1), (19, 1), (84672307, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 2011514590879 3 [(2, 1), (3, 1), (13, 1), (59, 1), (67, 1), (199, 1), (32783, 1)] (PBST.leaf) (PBST.leaf)))) (PBST.node 142076569757887 5 [(2, 1), (3, 7), (51137, 1), (635197, 1)] (PBST.node 4783175548891 3 [(2, 1), (3, 1), (5, 1), (159439184963, 1)] (PBST.node 2627130288637 2 [(2, 2), (3, 2), (7, 1), (53, 1), (8101, 1), (24281, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 8046058363517 2 [(2, 2), (2011514590879, 1)] (PBST.leaf) (PBST.leaf))) (PBST.node 3353501763110549 2 [(2, 2), (7, 2), (19, 1), (2153, 1), (418258559, 1)] (PBST.node 451722800929901 2 [(2, 2), (5, 2), (89, 1), (50755370891, 1)] (PBST.leaf) (PBST.leaf)) (PBST.node 6707003526221099 2 [(2, 1), (3353501763110549, 1)] (PBST.leaf) (PBST.leaf))))))

private def pRoot : PBST :=
  PBST.node 7481 6 [(2, 3), (5, 1), (11, 1), (17, 1)] (PBST.node 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (PBST.node 347 2 [(2, 1), (173, 1)] (pSub0) (pSub1)) (PBST.node 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)] (pSub2) (pSub3))) (PBST.node 274517 2 [(2, 2), (11, 1), (17, 1), (367, 1)] (PBST.node 32783 7 [(2, 1), (37, 1), (443, 1)] (pSub4) (pSub5)) (PBST.node 5130547 2 [(2, 1), (3, 1), (127, 1), (6733, 1)] (pSub6) (pSub7)))

private lemma pSub0_ok : checkPrattTree pRoot pSub0 = true := by decide
private lemma pSub1_ok : checkPrattTree pRoot pSub1 = true := by decide
private lemma pSub2_ok : checkPrattTree pRoot pSub2 = true := by decide
private lemma pSub3_ok : checkPrattTree pRoot pSub3 = true := by decide
private lemma pSub4_ok : checkPrattTree pRoot pSub4 = true := by decide
private lemma pSub5_ok : checkPrattTree pRoot pSub5 = true := by decide
private lemma pSub6_ok : checkPrattTree pRoot pSub6 = true := by decide
private lemma pSub7_ok : checkPrattTree pRoot pSub7 = true := by decide

private lemma check_pratt_ok : checkPrattTree pRoot pRoot = true := by
  conv_lhs => arg 2; unfold pRoot
  simp only [checkPrattTree, Bool.and_true, pSub0_ok, pSub1_ok, pSub2_ok, pSub3_ok, pSub4_ok, pSub5_ok, pSub6_ok, pSub7_ok]
  decide

private def nSub0 : NBST :=
  NBST.node 8 3 [(2, 3)] (some 108) (NBST.node 4 7 [(2, 2)] (some 104) (NBST.node 2 5 [(2, 1)] (some 102) (NBST.node 1 1 [] (some 101) (NBST.leaf) (NBST.leaf)) (NBST.node 3 1 [(3, 1)] (some 103) (NBST.leaf) (NBST.leaf))) (NBST.node 6 2 [(2, 1), (3, 1)] (some 106) (NBST.node 5 7 [(5, 1)] (some 105) (NBST.leaf) (NBST.leaf)) (NBST.node 7 1 [(7, 1)] (some 107) (NBST.leaf) (NBST.leaf)))) (NBST.node 12 1 [(2, 2), (3, 1)] (some 206) (NBST.node 10 3 [(2, 1), (5, 1)] (some 205) (NBST.node 9 1 [(3, 2)] (some 109) (NBST.leaf) (NBST.leaf)) (NBST.node 11 3 [(11, 1)] (some 1011) (NBST.leaf) (NBST.leaf))) (NBST.node 14 2 [(2, 1), (7, 1)] (some 207) (NBST.node 13 1 [(13, 1)] (some 1013) (NBST.leaf) (NBST.leaf)) (NBST.node 15 4 [(3, 1), (5, 1)] (some 305) (NBST.leaf) (NBST.leaf))))

private def nSub1 : NBST :=
  NBST.node 24 4 [(2, 3), (3, 1)] (some 308) (NBST.node 20 5 [(2, 2), (5, 1)] (some 405) (NBST.node 18 4 [(2, 1), (3, 2)] (some 209) (NBST.node 17 6 [(17, 1)] (some 1017) (NBST.leaf) (NBST.leaf)) (NBST.node 19 1 [(19, 1)] (some 1019) (NBST.leaf) (NBST.leaf))) (NBST.node 22 8 [(2, 1), (11, 1)] (some 1022) (NBST.node 21 1 [(3, 1), (7, 1)] (some 307) (NBST.leaf) (NBST.leaf)) (NBST.node 23 2 [(23, 1)] (some 1023) (NBST.leaf) (NBST.leaf)))) (NBST.node 28 10 [(2, 2), (7, 1)] (some 407) (NBST.node 26 2 [(2, 1), (13, 1)] (some 1026) (NBST.node 25 1 [(5, 2)] (some 505) (NBST.leaf) (NBST.leaf)) (NBST.node 27 1 [(3, 3)] (some 309) (NBST.leaf) (NBST.leaf))) (NBST.node 30 6 [(2, 1), (3, 1), (5, 1)] (some 506) (NBST.node 29 3 [(29, 1)] (some 1029) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub2 : NBST :=
  NBST.node 39 1 [(3, 1), (13, 1)] (some 1039) (NBST.node 35 3 [(5, 1), (7, 1)] (some 507) (NBST.node 33 1 [(3, 1), (11, 1)] (some 1033) (NBST.node 32 5 [(2, 5)] (some 408) (NBST.leaf) (NBST.leaf)) (NBST.node 34 10 [(2, 1), (17, 1)] (some 1034) (NBST.leaf) (NBST.leaf))) (NBST.node 37 3 [(37, 1)] (some 1037) (NBST.node 36 1 [(2, 2), (3, 2)] (some 409) (NBST.leaf) (NBST.leaf)) (NBST.node 38 4 [(2, 1), (19, 1)] (some 1038) (NBST.leaf) (NBST.leaf)))) (NBST.node 43 11 [(43, 1)] (some 1043) (NBST.node 41 2 [(41, 1)] (some 1041) (NBST.node 40 9 [(2, 3), (5, 1)] (some 508) (NBST.leaf) (NBST.leaf)) (NBST.node 42 1 [(2, 1), (3, 1), (7, 1)] (some 607) (NBST.leaf) (NBST.leaf))) (NBST.node 45 1 [(3, 2), (5, 1)] (some 509) (NBST.node 44 4 [(2, 2), (11, 1)] (some 1044) (NBST.leaf) (NBST.leaf)) (NBST.node 46 4 [(2, 1), (23, 1)] (some 1046) (NBST.leaf) (NBST.leaf))))

private def nSub3 : NBST :=
  NBST.node 55 5 [(5, 1), (11, 1)] (some 1055) (NBST.node 51 1 [(3, 1), (17, 1)] (some 1051) (NBST.node 49 1 [(7, 2)] (some 707) (NBST.node 48 5 [(2, 4), (3, 1)] (some 608) (NBST.leaf) (NBST.leaf)) (NBST.node 50 4 [(2, 1), (5, 2)] (some 2025) (NBST.leaf) (NBST.leaf))) (NBST.node 53 2 [(53, 1)] (some 1053) (NBST.node 52 3 [(2, 2), (13, 1)] (some 1052) (NBST.leaf) (NBST.leaf)) (NBST.node 54 8 [(2, 1), (3, 3)] (some 609) (NBST.leaf) (NBST.leaf)))) (NBST.node 59 4 [(59, 1)] (some 1059) (NBST.node 57 2 [(3, 1), (19, 1)] (some 1057) (NBST.node 56 2 [(2, 3), (7, 1)] (some 708) (NBST.leaf) (NBST.leaf)) (NBST.node 58 4 [(2, 1), (29, 1)] (some 1058) (NBST.leaf) (NBST.leaf))) (NBST.node 61 1 [(61, 1)] (some 1061) (NBST.node 60 15 [(2, 2), (3, 1), (5, 1)] (some 1205) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub4 : NBST :=
  NBST.node 70 3 [(2, 1), (5, 1), (7, 1)] (some 1405) (NBST.node 66 6 [(2, 1), (3, 1), (11, 1)] (some 1066) (NBST.node 64 1 [(2, 6)] (some 808) (NBST.node 63 1 [(3, 2), (7, 1)] (some 709) (NBST.leaf) (NBST.leaf)) (NBST.node 65 9 [(5, 1), (13, 1)] (some 1065) (NBST.leaf) (NBST.leaf))) (NBST.node 68 6 [(2, 2), (17, 1)] (some 1068) (NBST.node 67 4 [(67, 1)] (some 1067) (NBST.leaf) (NBST.leaf)) (NBST.node 69 1 [(3, 1), (23, 1)] (some 1069) (NBST.leaf) (NBST.leaf)))) (NBST.node 74 4 [(2, 1), (37, 1)] (some 1074) (NBST.node 72 1 [(2, 3), (3, 2)] (some 809) (NBST.node 71 2 [(71, 1)] (some 1071) (NBST.leaf) (NBST.leaf)) (NBST.node 73 4 [(73, 1)] (some 1073) (NBST.leaf) (NBST.leaf))) (NBST.node 76 15 [(2, 2), (19, 1)] (some 1076) (NBST.node 75 10 [(3, 1), (5, 2)] (some 1075) (NBST.leaf) (NBST.leaf)) (NBST.node 77 6 [(7, 1), (11, 1)] (some 1077) (NBST.leaf) (NBST.leaf))))

private def nSub5 : NBST :=
  NBST.node 86 3 [(2, 1), (43, 1)] (some 1086) (NBST.node 82 3 [(2, 1), (41, 1)] (some 1082) (NBST.node 80 7 [(2, 4), (5, 1)] (some 1605) (NBST.node 79 3 [(79, 1)] (some 1079) (NBST.leaf) (NBST.leaf)) (NBST.node 81 1 [(3, 4)] (some 909) (NBST.leaf) (NBST.leaf))) (NBST.node 84 2 [(2, 2), (3, 1), (7, 1)] (some 1084) (NBST.node 83 6 [(83, 1)] (some 1083) (NBST.leaf) (NBST.leaf)) (NBST.node 85 9 [(5, 1), (17, 1)] (some 1085) (NBST.leaf) (NBST.leaf)))) (NBST.node 90 2 [(2, 1), (3, 2), (5, 1)] (some 1506) (NBST.node 88 10 [(2, 3), (11, 1)] (some 1088) (NBST.node 87 1 [(3, 1), (29, 1)] (some 1087) (NBST.leaf) (NBST.leaf)) (NBST.node 89 2 [(89, 1)] (some 1089) (NBST.leaf) (NBST.leaf))) (NBST.node 92 2 [(2, 2), (23, 1)] (some 1092) (NBST.node 91 1 [(7, 1), (13, 1)] (some 1091) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub6 : NBST :=
  NBST.node 101 0 [(101, 1)] none (NBST.node 97 1 [(97, 1)] (some 1097) (NBST.node 95 2 [(5, 1), (19, 1)] (some 1095) (NBST.node 94 3 [(2, 1), (47, 1)] (some 1094) (NBST.leaf) (NBST.leaf)) (NBST.node 96 4 [(2, 5), (3, 1)] (some 1096) (NBST.leaf) (NBST.leaf))) (NBST.node 99 4 [(3, 2), (11, 1)] (some 1099) (NBST.node 98 4 [(2, 1), (7, 2)] (some 1098) (NBST.leaf) (NBST.leaf)) (NBST.node 100 6 [(2, 2), (5, 2)] (some 2504) (NBST.leaf) (NBST.leaf)))) (NBST.node 105 6 [(3, 1), (5, 1), (7, 1)] (some 1507) (NBST.node 103 0 [(103, 1)] none (NBST.node 102 4 [(2, 1), (3, 1), (17, 1)] (some 1706) (NBST.leaf) (NBST.leaf)) (NBST.node 104 6 [(2, 3), (13, 1)] (some 1308) (NBST.leaf) (NBST.leaf))) (NBST.node 107 0 [(107, 1)] none (NBST.node 106 1 [(2, 1), (53, 1)] (some 2053) (NBST.leaf) (NBST.leaf)) (NBST.node 108 2 [(2, 2), (3, 3)] (some 1209) (NBST.leaf) (NBST.leaf))))

private def nSub7 : NBST :=
  NBST.node 308 3 [(2, 2), (7, 1), (11, 1)] (some 4077) (NBST.node 208 6 [(2, 4), (13, 1)] (some 2608) (NBST.node 206 0 [(2, 1), (103, 1)] none (NBST.node 205 2 [(5, 1), (41, 1)] (some 4105) (NBST.leaf) (NBST.leaf)) (NBST.node 207 1 [(3, 2), (23, 1)] (some 2309) (NBST.leaf) (NBST.leaf))) (NBST.node 305 3 [(5, 1), (61, 1)] (some 5061) (NBST.node 209 3 [(11, 1), (19, 1)] (some 11019) (NBST.leaf) (NBST.leaf)) (NBST.node 307 0 [(307, 1)] none (NBST.leaf) (NBST.leaf)))) (NBST.node 408 4 [(2, 3), (3, 1), (17, 1)] (some 5108) (NBST.node 405 4 [(3, 4), (5, 1)] (some 4509) (NBST.node 309 0 [(3, 1), (103, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 407 9 [(11, 1), (37, 1)] (some 11037) (NBST.leaf) (NBST.leaf))) (NBST.node 505 0 [(5, 1), (101, 1)] none (NBST.node 409 0 [(409, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub8 : NBST :=
  NBST.node 708 1 [(2, 2), (3, 1), (59, 1)] (some 11806) (NBST.node 607 0 [(607, 1)] none (NBST.node 508 8 [(2, 2), (127, 1)] (some 12704) (NBST.node 507 2 [(3, 1), (13, 2)] (some 13039) (NBST.leaf) (NBST.leaf)) (NBST.node 509 0 [(509, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 609 7 [(3, 1), (7, 1), (29, 1)] (some 7087) (NBST.node 608 4 [(2, 5), (19, 1)] (some 7608) (NBST.leaf) (NBST.leaf)) (NBST.node 707 0 [(7, 1), (101, 1)] none (NBST.leaf) (NBST.leaf)))) (NBST.node 909 0 [(3, 2), (101, 1)] none (NBST.node 808 0 [(2, 3), (101, 1)] none (NBST.node 709 0 [(709, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 809 0 [(809, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 1013 0 [(1013, 1)] none (NBST.node 1011 2 [(3, 1), (337, 1)] (some 30337) (NBST.leaf) (NBST.leaf)) (NBST.node 1017 5 [(3, 2), (113, 1)] (some 11309) (NBST.leaf) (NBST.leaf))))

private def nSub9 : NBST :=
  NBST.node 1037 2 [(17, 1), (61, 1)] (some 17061) (NBST.node 1029 2 [(3, 1), (7, 3)] (some 14707) (NBST.node 1023 1 [(3, 1), (11, 1), (31, 1)] (some 11093) (NBST.node 1022 7 [(2, 1), (7, 1), (73, 1)] (some 14073) (NBST.leaf) (NBST.leaf)) (NBST.node 1026 1 [(2, 1), (3, 3), (19, 1)] (some 11409) (NBST.leaf) (NBST.leaf))) (NBST.node 1033 0 [(1033, 1)] none (NBST.node 1031 0 [(1031, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1034 9 [(2, 1), (11, 1), (47, 1)] (some 11094) (NBST.leaf) (NBST.leaf)))) (NBST.node 1043 10 [(7, 1), (149, 1)] (some 14907) (NBST.node 1039 0 [(1039, 1)] none (NBST.node 1038 3 [(2, 1), (3, 1), (173, 1)] (some 17306) (NBST.leaf) (NBST.leaf)) (NBST.node 1041 1 [(3, 1), (347, 1)] (some 30347) (NBST.leaf) (NBST.leaf))) (NBST.node 1046 3 [(2, 1), (523, 1)] (some 20523) (NBST.node 1044 3 [(2, 2), (3, 2), (29, 1)] (some 11609) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub10 : NBST :=
  NBST.node 1061 0 [(1061, 1)] none (NBST.node 1055 4 [(5, 1), (211, 1)] (some 21105) (NBST.node 1052 2 [(2, 2), (263, 1)] (some 20526) (NBST.node 1051 0 [(1051, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1053 1 [(3, 4), (13, 1)] (some 11709) (NBST.leaf) (NBST.leaf))) (NBST.node 1058 3 [(2, 1), (23, 2)] (some 20529) (NBST.node 1057 1 [(7, 1), (151, 1)] (some 15107) (NBST.leaf) (NBST.leaf)) (NBST.node 1059 3 [(3, 1), (353, 1)] (some 30353) (NBST.leaf) (NBST.leaf)))) (NBST.node 1067 3 [(11, 1), (97, 1)] (some 11097) (NBST.node 1065 8 [(3, 1), (5, 1), (71, 1)] (some 15071) (NBST.node 1062 11 [(2, 1), (3, 2), (59, 1)] (some 11809) (NBST.leaf) (NBST.leaf)) (NBST.node 1066 5 [(2, 1), (13, 1), (41, 1)] (some 13082) (NBST.leaf) (NBST.leaf))) (NBST.node 1069 0 [(1069, 1)] none (NBST.node 1068 5 [(2, 2), (3, 1), (89, 1)] (some 12089) (NBST.leaf) (NBST.leaf)) (NBST.node 1071 1 [(3, 2), (7, 1), (17, 1)] (some 11909) (NBST.leaf) (NBST.leaf))))

private def nSub11 : NBST :=
  NBST.node 1083 5 [(3, 1), (19, 2)] (some 19057) (NBST.node 1077 5 [(3, 1), (359, 1)] (some 30359) (NBST.node 1075 9 [(5, 2), (43, 1)] (some 21505) (NBST.node 1074 3 [(2, 1), (3, 1), (179, 1)] (some 17906) (NBST.leaf) (NBST.leaf)) (NBST.node 1076 14 [(2, 2), (269, 1)] (some 20538) (NBST.leaf) (NBST.leaf))) (NBST.node 1079 2 [(13, 1), (83, 1)] (some 13083) (NBST.node 1078 8 [(2, 1), (7, 2), (11, 1)] (some 11098) (NBST.leaf) (NBST.leaf)) (NBST.node 1082 2 [(2, 1), (541, 1)] (some 20541) (NBST.leaf) (NBST.leaf)))) (NBST.node 1087 0 [(1087, 1)] none (NBST.node 1085 8 [(5, 1), (7, 1), (31, 1)] (some 15507) (NBST.node 1084 1 [(2, 2), (271, 1)] (some 20542) (NBST.leaf) (NBST.leaf)) (NBST.node 1086 2 [(2, 1), (3, 1), (181, 1)] (some 18106) (NBST.leaf) (NBST.leaf))) (NBST.node 1089 1 [(3, 2), (11, 2)] (some 11099) (NBST.node 1088 9 [(2, 6), (17, 1)] (some 13608) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub12 : NBST :=
  NBST.node 1099 3 [(7, 1), (157, 1)] (some 15707) (NBST.node 1095 1 [(3, 1), (5, 1), (73, 1)] (some 15073) (NBST.node 1093 0 [(1093, 1)] none (NBST.node 1092 1 [(2, 2), (3, 1), (7, 1), (13, 1)] (some 12091) (NBST.leaf) (NBST.leaf)) (NBST.node 1094 2 [(2, 1), (547, 1)] (some 20547) (NBST.leaf) (NBST.leaf))) (NBST.node 1097 0 [(1097, 1)] none (NBST.node 1096 3 [(2, 3), (137, 1)] (some 13708) (NBST.leaf) (NBST.leaf)) (NBST.node 1098 3 [(2, 1), (3, 2), (61, 1)] (some 12209) (NBST.leaf) (NBST.leaf)))) (NBST.node 1405 2 [(5, 1), (281, 1)] (some 28105) (NBST.node 1209 1 [(3, 1), (13, 1), (31, 1)] (some 13093) (NBST.node 1205 14 [(5, 1), (241, 1)] (some 24105) (NBST.leaf) (NBST.leaf)) (NBST.node 1308 5 [(2, 2), (3, 1), (109, 1)] (some 20654) (NBST.leaf) (NBST.leaf))) (NBST.node 1507 5 [(11, 1), (137, 1)] (some 110137) (NBST.node 1506 1 [(2, 1), (3, 1), (251, 1)] (some 20753) (NBST.leaf) (NBST.leaf)) (NBST.node 1605 6 [(3, 1), (5, 1), (107, 1)] (some 30535) (NBST.leaf) (NBST.leaf))))

private def nSub13 : NBST :=
  NBST.node 4509 3 [(3, 3), (167, 1)] (some 167027) (NBST.node 2504 5 [(2, 3), (313, 1)] (some 31308) (NBST.node 2053 0 [(2053, 1)] none (NBST.node 2025 3 [(3, 4), (5, 2)] (some 22509) (NBST.leaf) (NBST.leaf)) (NBST.node 2309 0 [(2309, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 4077 2 [(3, 3), (151, 1)] (some 45309) (NBST.node 2608 5 [(2, 4), (163, 1)] (some 32608) (NBST.leaf) (NBST.leaf)) (NBST.node 4105 1 [(5, 1), (821, 1)] (some 50821) (NBST.leaf) (NBST.leaf)))) (NBST.node 7608 3 [(2, 3), (3, 1), (317, 1)] (some 80951) (NBST.node 5108 3 [(2, 2), (1277, 1)] (some 127704) (NBST.node 5061 2 [(3, 1), (7, 1), (241, 1)] (some 70723) (NBST.leaf) (NBST.leaf)) (NBST.node 7087 6 [(19, 1), (373, 1)] (some 190373) (NBST.leaf) (NBST.leaf))) (NBST.node 11037 8 [(3, 1), (13, 1), (283, 1)] (some 130849) (NBST.node 11019 2 [(3, 1), (3673, 1)] (some 303673) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub14 : NBST :=
  NBST.node 11609 2 [(13, 1), (19, 1), (47, 1)] (some 130893) (NBST.node 11098 7 [(2, 1), (31, 1), (179, 1)] (some 179062) (NBST.node 11094 8 [(2, 1), (3, 1), (43, 2)] (some 129086) (NBST.node 11093 0 [(11093, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 11097 2 [(3, 4), (137, 1)] (some 123309) (NBST.leaf) (NBST.leaf))) (NBST.node 11309 4 [(43, 1), (263, 1)] (some 263043) (NBST.node 11099 0 [(11, 1), (1009, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 11409 0 [(3, 1), (3803, 1)] none (NBST.leaf) (NBST.leaf)))) (NBST.node 11909 0 [(11909, 1)] none (NBST.node 11806 0 [(2, 1), (5903, 1)] none (NBST.node 11709 0 [(3, 2), (1301, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 11809 10 [(7, 2), (241, 1)] (some 168707) (NBST.leaf) (NBST.leaf))) (NBST.node 12091 0 [(107, 1), (113, 1)] none (NBST.node 12089 4 [(7, 1), (11, 1), (157, 1)] (some 157077) (NBST.leaf) (NBST.leaf)) (NBST.node 12209 2 [(29, 1), (421, 1)] (some 290421) (NBST.leaf) (NBST.leaf))))

private def nSub15 : NBST :=
  NBST.node 14707 1 [(7, 1), (11, 1), (191, 1)] (some 191077) (NBST.node 13093 0 [(13093, 1)] none (NBST.node 13082 4 [(2, 1), (31, 1), (211, 1)] (some 206541) (NBST.node 13039 1 [(13, 1), (17, 1), (59, 1)] (some 170767) (NBST.leaf) (NBST.leaf)) (NBST.node 13083 1 [(3, 1), (7, 2), (89, 1)] (some 147089) (NBST.leaf) (NBST.leaf))) (NBST.node 13708 2 [(2, 2), (23, 1), (149, 1)] (some 149092) (NBST.node 13608 8 [(2, 3), (3, 5), (7, 1)] (some 140972) (NBST.leaf) (NBST.leaf)) (NBST.node 14073 6 [(3, 1), (4691, 1)] (some 304691) (NBST.leaf) (NBST.leaf)))) (NBST.node 15107 0 [(15107, 1)] none (NBST.node 15071 7 [(7, 1), (2153, 1)] (some 215307) (NBST.node 14907 9 [(3, 1), (4969, 1)] (some 304969) (NBST.leaf) (NBST.leaf)) (NBST.node 15073 0 [(15073, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 15707 2 [(113, 1), (139, 1)] (some 1130139) (NBST.node 15507 7 [(3, 2), (1723, 1)] (some 172309) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub16 : NBST :=
  NBST.node 20538 13 [(2, 1), (3, 2), (7, 1), (163, 1)] (some 210978) (NBST.node 19057 4 [(17, 1), (19, 1), (59, 1)] (some 323059) (NBST.node 17906 2 [(2, 1), (7, 1), (1279, 1)] (some 208953) (NBST.node 17306 2 [(2, 1), (17, 1), (509, 1)] (some 208653) (NBST.leaf) (NBST.leaf)) (NBST.node 18106 1 [(2, 1), (11, 1), (823, 1)] (some 220823) (NBST.leaf) (NBST.leaf))) (NBST.node 20526 1 [(2, 1), (3, 1), (11, 1), (311, 1)] (some 220933) (NBST.node 20523 2 [(3, 1), (6841, 1)] (some 306841) (NBST.leaf) (NBST.leaf)) (NBST.node 20529 2 [(3, 2), (2281, 1)] (some 228109) (NBST.leaf) (NBST.leaf)))) (NBST.node 20654 4 [(2, 1), (23, 1), (449, 1)] (some 230898) (NBST.node 20542 0 [(2, 1), (10271, 1)] none (NBST.node 20541 1 [(3, 1), (41, 1), (167, 1)] (some 306847) (NBST.leaf) (NBST.leaf)) (NBST.node 20547 1 [(3, 3), (761, 1)] (some 228309) (NBST.leaf) (NBST.leaf))) (NBST.node 20853 2 [(3, 2), (7, 1), (331, 1)] (some 210993) (NBST.node 20753 0 [(20753, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 21105 3 [(3, 2), (5, 1), (7, 1), (67, 1)] (some 234509) (NBST.leaf) (NBST.leaf))))

private def nSub17 : NBST :=
  NBST.node 30353 2 [(127, 1), (239, 1)] (some 1270239) (NBST.node 29037 2 [(3, 1), (9679, 1)] (some 309679) (NBST.node 24105 13 [(3, 1), (5, 1), (1607, 1)] (some 482105) (NBST.node 22509 2 [(3, 2), (41, 1), (61, 1)] (some 369061) (NBST.leaf) (NBST.leaf)) (NBST.node 28105 1 [(5, 1), (7, 1), (11, 1), (73, 1)] (some 365077) (NBST.leaf) (NBST.leaf))) (NBST.node 30347 0 [(30347, 1)] none (NBST.node 30337 1 [(23, 1), (1319, 1)] (some 1319023) (NBST.leaf) (NBST.leaf)) (NBST.node 30349 1 [(11, 1), (31, 1), (89, 1)] (some 310979) (NBST.leaf) (NBST.leaf)))) (NBST.node 32608 4 [(2, 5), (1019, 1)] (some 408152) (NBST.node 30535 5 [(5, 1), (31, 1), (197, 1)] (some 310985) (NBST.node 30359 4 [(7, 1), (4337, 1)] (some 433707) (NBST.leaf) (NBST.leaf)) (NBST.node 31308 4 [(2, 2), (3, 1), (2609, 1)] (some 407827) (NBST.leaf) (NBST.leaf))) (NBST.node 50821 0 [(50821, 1)] none (NBST.node 45309 1 [(3, 1), (11, 1), (1373, 1)] (some 1104119) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub18 : NBST :=
  NBST.node 140789 3 [(11, 1), (12799, 1)] (some 11012799) (NBST.node 127704 2 [(2, 3), (3, 1), (17, 1), (313, 1)] (some 1360939) (NBST.node 110137 4 [(241, 1), (457, 1)] (some 2410457) (NBST.node 80951 2 [(13, 2), (479, 1)] (some 1306227) (NBST.leaf) (NBST.leaf)) (NBST.node 123309 1 [(3, 3), (4567, 1)] (some 2704567) (NBST.leaf) (NBST.leaf))) (NBST.node 130849 7 [(17, 1), (43, 1), (179, 1)] (some 1707697) (NBST.node 129086 7 [(2, 1), (19, 1), (43, 1), (79, 1)] (some 1580817) (NBST.leaf) (NBST.leaf)) (NBST.node 130893 1 [(3, 1), (7, 1), (23, 1), (271, 1)] (some 1610813) (NBST.leaf) (NBST.leaf)))) (NBST.node 157077 3 [(3, 2), (31, 1), (563, 1)] (some 1689093) (NBST.node 147089 0 [(147089, 1)] none (NBST.node 140972 7 [(2, 2), (13, 1), (2711, 1)] (some 2605422) (NBST.leaf) (NBST.leaf)) (NBST.node 149092 1 [(2, 2), (37273, 1)] (some 2074546) (NBST.leaf) (NBST.leaf))) (NBST.node 167027 2 [(7, 1), (107, 1), (223, 1)] (some 2230749) (NBST.node 158808 6 [(2, 3), (3, 1), (13, 1), (509, 1)] (some 1985108) (NBST.leaf) (NBST.leaf)) (NBST.node 168707 9 [(7, 2), (11, 1), (313, 1)] (some 2191077) (NBST.leaf) (NBST.leaf))))

private def nSub19 : NBST :=
  NBST.node 210978 12 [(2, 1), (3, 3), (3907, 1)] (some 2344209) (NBST.node 191077 0 [(109, 1), (1753, 1)] none (NBST.node 179062 6 [(2, 1), (13, 1), (71, 1), (97, 1)] (some 1846097) (NBST.node 172309 6 [(37, 1), (4657, 1)] (some 3704657) (NBST.leaf) (NBST.leaf)) (NBST.node 190373 5 [(127, 1), (1499, 1)] (some 12701499) (NBST.leaf) (NBST.leaf))) (NBST.node 208653 1 [(3, 1), (157, 1), (443, 1)] (some 3069551) (NBST.node 206541 3 [(3, 2), (53, 1), (433, 1)] (some 2294909) (NBST.leaf) (NBST.leaf)) (NBST.node 208953 1 [(3, 3), (71, 1), (109, 1)] (some 2130981) (NBST.leaf) (NBST.leaf)))) (NBST.node 220933 0 [(220933, 1)] none (NBST.node 215307 6 [(3, 2), (47, 1), (509, 1)] (some 2392309) (NBST.node 210993 1 [(3, 1), (53, 1), (1327, 1)] (some 3981053) (NBST.leaf) (NBST.leaf)) (NBST.node 220823 0 [(23, 1), (9601, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 228309 0 [(3, 1), (76103, 1)] none (NBST.node 228109 1 [(7, 1), (32587, 1)] (some 3258707) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub20 : NBST :=
  NBST.node 305687 0 [(43, 1), (7109, 1)] none (NBST.node 290421 1 [(3, 2), (23, 2), (61, 1)] (some 3226909) (NBST.node 234509 2 [(11, 1), (21319, 1)] (some 11021319) (NBST.node 230935 7 [(5, 1), (46187, 1)] (some 4618705) (NBST.leaf) (NBST.leaf)) (NBST.node 263043 3 [(3, 2), (11, 1), (2657, 1)] (some 2657099) (NBST.leaf) (NBST.leaf))) (NBST.node 304691 5 [(17, 1), (17923, 1)] (some 17017923) (NBST.node 303673 1 [(59, 1), (5147, 1)] (some 5147059) (NBST.leaf) (NBST.leaf)) (NBST.node 304969 8 [(7, 1), (19, 1), (2293, 1)] (some 4356707) (NBST.leaf) (NBST.leaf)))) (NBST.node 310979 0 [(101, 1), (3079, 1)] none (NBST.node 306847 0 [(306847, 1)] none (NBST.node 306841 1 [(37, 1), (8293, 1)] (some 3708293) (NBST.leaf) (NBST.leaf)) (NBST.node 309679 1 [(53, 1), (5843, 1)] (some 5305843) (NBST.leaf) (NBST.leaf))) (NBST.node 323059 3 [(11, 1), (43, 1), (683, 1)] (some 4307513) (NBST.node 310985 4 [(5, 1), (37, 1), (41, 2)] (some 4107585) (NBST.leaf) (NBST.leaf)) (NBST.node 365077 0 [(181, 1), (2017, 1)] none (NBST.leaf) (NBST.leaf))))

private def nSub21 : NBST :=
  NBST.node 1306227 1 [(3, 1), (13, 1), (33493, 1)] (some 33493039) (NBST.node 482105 12 [(5, 1), (13, 1), (7417, 1)] (some 5096421) (NBST.node 408152 3 [(2, 3), (163, 1), (313, 1)] (some 6260652) (NBST.node 407827 3 [(7, 3), (29, 1), (41, 1)] (some 4109947) (NBST.leaf) (NBST.leaf)) (NBST.node 433707 3 [(3, 1), (144569, 1)] (some 14456903) (NBST.leaf) (NBST.leaf))) (NBST.node 1130139 1 [(3, 3), (19, 1), (2203, 1)] (some 12557109) (NBST.node 1104119 0 [(1104119, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1270239 1 [(3, 1), (423413, 1)] (some 30423413) (NBST.leaf) (NBST.leaf)))) (NBST.node 1610813 0 [(1610813, 1)] none (NBST.node 1360939 1 [(73, 1), (103, 1), (181, 1)] (some 18107519) (NBST.node 1319023 0 [(1319023, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1580817 6 [(3, 1), (7, 1), (75277, 1)] (some 21075277) (NBST.leaf) (NBST.leaf))) (NBST.node 1707697 6 [(31, 2), (1777, 1)] (some 17770961) (NBST.node 1689093 2 [(3, 6), (7, 1), (331, 1)] (some 18767709) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub22 : NBST :=
  NBST.node 2344209 11 [(3, 1), (7, 2), (37, 1), (431, 1)] (some 33488707) (NBST.node 2130981 0 [(3, 1), (710327, 1)] none (NBST.node 1985108 5 [(2, 2), (29, 1), (109, 1), (157, 1)] (some 20992554) (NBST.node 1970359 0 [(1970359, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 2074546 0 [(2, 1), (1037273, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 2230749 1 [(3, 2), (71, 1), (3491, 1)] (some 24786109) (NBST.node 2191077 8 [(3, 3), (7, 1), (11593, 1)] (some 24345309) (NBST.leaf) (NBST.leaf)) (NBST.node 2294909 2 [(647, 1), (3547, 1)] (some 35470647) (NBST.leaf) (NBST.leaf)))) (NBST.node 2654087 2 [(359, 1), (7393, 1)] (some 35907393) (NBST.node 2410457 3 [(7, 2), (49193, 1)] (some 34435107) (NBST.node 2392309 5 [(19, 1), (37, 1), (41, 1), (83, 1)] (some 28823083) (NBST.leaf) (NBST.leaf)) (NBST.node 2605422 6 [(2, 1), (3, 1), (434237, 1)] (some 30868474) (NBST.leaf) (NBST.leaf))) (NBST.node 2704567 0 [(2704567, 1)] none (NBST.node 2657099 2 [(43, 1), (61, 1), (1013, 1)] (some 43061793) (NBST.leaf) (NBST.leaf)) (NBST.node 3069551 0 [(3069551, 1)] none (NBST.leaf) (NBST.leaf))))

private def nSub23 : NBST :=
  NBST.node 4356707 7 [(199, 1), (21893, 1)] (some 199021893) (NBST.node 3981053 0 [(103, 1), (38651, 1)] none (NBST.node 3704657 5 [(11, 2), (17, 1), (1801, 1)] (some 110336787) (NBST.node 3258707 0 [(3258707, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 3708293 0 [(3708293, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 4109947 2 [(19, 1), (199, 1), (1087, 1)] (some 190216313) (NBST.node 4107585 3 [(3, 1), (5, 1), (41, 1), (6679, 1)] (some 50821517) (NBST.leaf) (NBST.leaf)) (NBST.node 4307513 2 [(7, 1), (563, 1), (1093, 1)] (some 56307651) (NBST.leaf) (NBST.leaf)))) (NBST.node 5147059 0 [(5147059, 1)] none (NBST.node 4793077 0 [(4793077, 1)] none (NBST.node 4618705 6 [(5, 1), (7, 1), (13, 1), (10151, 1)] (some 50923741) (NBST.leaf) (NBST.leaf)) (NBST.node 5096421 11 [(3, 2), (11, 1), (51479, 1)] (some 51479099) (NBST.leaf) (NBST.leaf))) (NBST.node 6260652 2 [(2, 2), (3, 6), (19, 1), (113, 1)] (some 64410972) (NBST.node 5305843 0 [(1721, 1), (3083, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub24 : NBST :=
  NBST.node 18767709 1 [(3, 2), (41, 1), (181, 1), (281, 1)] (some 222630843) (NBST.node 14456903 2 [(23, 1), (628561, 1)] (some 230628561) (NBST.node 12557109 0 [(3, 1), (4185703, 1)] none (NBST.node 11021319 1 [(3, 3), (408197, 1)] (some 122459109) (NBST.leaf) (NBST.leaf)) (NBST.node 12701499 4 [(3, 1), (17, 1), (271, 1), (919, 1)] (some 138210919) (NBST.leaf) (NBST.leaf))) (NBST.node 17770961 5 [(13, 1), (1366997, 1)] (some 1301366997) (NBST.node 17017923 4 [(3, 1), (13, 1), (436357, 1)] (some 305672641) (NBST.leaf) (NBST.leaf)) (NBST.node 18107519 0 [(2083, 1), (8693, 1)] none (NBST.leaf) (NBST.leaf)))) (NBST.node 24345309 7 [(3, 1), (17, 1), (477359, 1)] (some 477359051) (NBST.node 20992554 4 [(2, 1), (3, 3), (11, 1), (59, 1), (599, 1)] (some 306997518) (NBST.node 19097163 4 [(3, 2), (2121907, 1)] (some 306365721) (NBST.leaf) (NBST.leaf)) (NBST.node 21075277 5 [(83, 1), (253919, 1)] (some 253919083) (NBST.leaf) (NBST.leaf))) (NBST.node 28823083 4 [(251, 1), (114833, 1)] (some 1148330251) (NBST.node 24786109 0 [(24786109, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 30423413 0 [(30423413, 1)] none (NBST.leaf) (NBST.leaf))))

private def nSub25 : NBST :=
  NBST.node 50923741 5 [(11, 1), (4629431, 1)] (some 1104629431) (NBST.node 35470647 1 [(3, 2), (3941183, 1)] (some 394118309) (NBST.node 33493039 0 [(223, 1), (150193, 1)] none (NBST.node 33488707 10 [(7, 2), (29, 1), (23567, 1)] (some 490683443) (NBST.leaf) (NBST.leaf)) (NBST.node 34435107 2 [(3, 2), (7, 1), (53, 1), (10313, 1)] (some 371092817) (NBST.leaf) (NBST.leaf))) (NBST.node 43061793 1 [(3, 1), (14353931, 1)] (some 1435393103) (NBST.node 35907393 1 [(3, 1), (23, 1), (31, 1), (16787, 1)] (some 1196913103) (NBST.leaf) (NBST.leaf)) (NBST.node 50821517 2 [(17, 2), (175853, 1)] (some 1758530289) (NBST.leaf) (NBST.leaf)))) (NBST.node 110336787 4 [(3, 2), (11, 1), (523, 1), (2131, 1)] (some 1114513099) (NBST.node 56307651 1 [(3, 1), (379, 1), (49523, 1)] (some 1137049523) (NBST.node 51479099 10 [(7, 1), (37, 1), (198761, 1)] (some 707354157) (NBST.leaf) (NBST.leaf)) (NBST.node 64410972 1 [(2, 2), (3, 1), (29, 1), (185089, 1)] (some 1160555267) (NBST.leaf) (NBST.leaf))) (NBST.node 122459109 0 [(3, 1), (17, 1), (2401159, 1)] none (NBST.node 118290931 1 [(11, 2), (977611, 1)] (some 1210977611) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub26 : NBST :=
  NBST.node 306997518 3 [(2, 1), (3, 1), (53, 1), (965401, 1)] (some 5116625306) (NBST.node 230628561 1 [(3, 1), (29, 1), (31, 1), (85513, 1)] (some 2479877093) (NBST.node 199021893 6 [(3, 1), (7, 1), (9477233, 1)] (some 2109477233) (NBST.node 190216313 1 [(7, 1), (71, 1), (382729, 1)] (some 2717375907) (NBST.leaf) (NBST.leaf)) (NBST.node 222630843 0 [(3, 1), (74210281, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 305672641 3 [(881, 1), (346961, 1)] (some 3469610881) (NBST.node 253919083 4 [(11, 1), (157, 1), (147029, 1)] (some 15701617319) (NBST.leaf) (NBST.leaf)) (NBST.node 306365721 3 [(3, 1), (17, 2), (449, 1), (787, 1)] (some 3533630867) (NBST.leaf) (NBST.leaf)))) (NBST.node 477359051 6 [(13, 1), (36719927, 1)] (some 13036719927) (NBST.node 371092817 1 [(8867, 1), (41851, 1)] (some 4185108867) (NBST.node 339214091 4 [(181, 1), (1874111, 1)] (some 18101874111) (NBST.leaf) (NBST.leaf)) (NBST.node 394118309 0 [(13, 2), (2332061, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 707354157 9 [(3, 1), (1559, 1), (151241, 1)] (some 15124104677) (NBST.node 490683443 9 [(73, 1), (6721691, 1)] (some 6721691073) (NBST.leaf) (NBST.leaf)) (NBST.node 1104629431 4 [(71, 1), (1109, 1), (14029, 1)] (some 15558161071) (NBST.leaf) (NBST.leaf))))

private def nSub27 : NBST :=
  NBST.node 1631770847 2 [(7, 1), (59, 1), (101, 1), (39119, 1)] (some 27383305959) (NBST.node 1196913103 0 [(29021, 1), (41243, 1)] none (NBST.node 1148330251 3 [(271, 1), (1433, 1), (2957, 1)] (some 27104237381) (NBST.node 1137049523 0 [(109, 1), (10431647, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1160555267 0 [(79, 1), (14690573, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 1301366997 4 [(3, 2), (7, 1), (37, 1), (558287, 1)] (some 14459633309) (NBST.node 1210977611 0 [(1210977611, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 1435393103 0 [(1435393103, 1)] none (NBST.leaf) (NBST.leaf)))) (NBST.node 2717375907 0 [(3, 1), (905791969, 1)] none (NBST.node 2109477233 5 [(293, 1), (331, 1), (21751, 1)] (some 21751096983) (NBST.node 1758530289 1 [(3, 1), (797, 1), (735479, 1)] (some 23910735479) (NBST.leaf) (NBST.leaf)) (NBST.node 2479877093 0 [(19, 1), (130519847, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 3533630867 2 [(13, 1), (3793, 1), (71663, 1)] (some 37930931619) (NBST.node 3469610881 2 [(11, 1), (19, 1), (23, 1), (721783, 1)] (some 43707939613) (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub28 : NBST :=
  NBST.node 15921615707 2 [(47, 1), (338757781, 1)] (some 338757781047) (NBST.node 14459633309 3 [(11, 1), (61, 1), (1583, 1), (13613, 1)] (some 149743096563) (NBST.node 6721691073 8 [(3, 1), (40507, 1), (55313, 1)] (some 121521055313) (NBST.node 5116625306 2 [(2, 1), (13, 1), (139, 1), (1415779, 1)] (some 130393586562) (NBST.leaf) (NBST.leaf)) (NBST.node 13036719927 5 [(3, 1), (7, 1), (11, 2), (5130547, 1)] (some 153916410847) (NBST.leaf) (NBST.leaf))) (NBST.node 15558161071 3 [(181, 1), (85956691, 1)] (some 181085956691) (NBST.node 15124104677 8 [(11, 1), (79, 1), (17404033, 1)] (some 191444363079) (NBST.leaf) (NBST.leaf)) (NBST.node 15701617319 3 [(1993, 1), (7878383, 1)] (some 199307878383) (NBST.leaf) (NBST.leaf)))) (NBST.node 27104237381 2 [(13, 1), (5167, 1), (403511, 1)] (some 516705245643) (NBST.node 21751096983 4 [(3, 1), (7, 1), (11, 1), (29, 1), (157, 1), (20681, 1)] (some 227284190957) (NBST.node 18101874111 3 [(3, 1), (151, 1), (39959987, 1)] (some 399599870453) (NBST.leaf) (NBST.leaf)) (NBST.node 23910735479 0 [(118669, 1), (201491, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 37930931619 1 [(3, 1), (7, 1), (73, 1), (24742943, 1)] (some 511074228829) (NBST.node 27383305959 1 [(3, 3), (1014196517, 1)] (some 309127768653) (NBST.leaf) (NBST.leaf)) (NBST.node 43707939613 1 [(13, 1), (2657, 1), (1265393, 1)] (some 1265393034541) (NBST.leaf) (NBST.leaf))))

private def nSub29 : NBST :=
  NBST.node 309127768653 0 [(3, 1), (11, 1), (9367508141, 1)] none (NBST.node 181085956691 2 [(41, 1), (67, 1), (65921353, 1)] (some 2747065921353) (NBST.node 149743096563 2 [(3, 1), (131, 1), (381025691, 1)] (some 3049914365521) (NBST.node 130393586562 1 [(2, 1), (3, 1), (21732264427, 1)] (some 2065196793281) (NBST.leaf) (NBST.leaf)) (NBST.node 153916410847 4 [(29, 1), (3313, 1), (1602011, 1)] (some 3313046458319) (NBST.leaf) (NBST.leaf))) (NBST.node 199307878383 2 [(3, 1), (743, 1), (2447, 1), (36541, 1)] (some 2229089415827) (NBST.node 191444363079 7 [(3, 1), (6337, 1), (10070189, 1)] (some 3063814787693) (NBST.leaf) (NBST.leaf)) (NBST.node 227284190957 3 [(59, 1), (3852274423, 1)] (some 3852274423059) (NBST.leaf) (NBST.leaf)))) (NBST.node 516705245643 1 [(3, 1), (37, 1), (67103, 1), (69371, 1)] (some 6937107448433) (NBST.node 399599870453 2 [(7, 2), (23, 1), (617, 1), (574667, 1)] (some 4319092521387) (NBST.node 338757781047 1 [(3, 1), (7, 2), (23917, 1), (96353, 1)] (some 3515799096353) (NBST.leaf) (NBST.leaf)) (NBST.node 511074228829 0 [(25097, 1), (20363957, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 1685451530721 6 [(3, 1), (7, 1), (3853, 1), (20830417, 1)] (some 26971062491251) (NBST.node 1265393034541 0 [(657661, 1), (1924081, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nSub30 : NBST :=
  NBST.node 4319092521387 1 [(3, 3), (7, 1), (353, 1), (64737511, 1)] (some 45316257709531) (NBST.node 3063814787693 6 [(11, 1), (79, 1), (137, 1), (25734881, 1)] (some 35256786970869) (NBST.node 2747065921353 1 [(3, 2), (13, 2), (1806091993, 1)] (some 130211312763181) (NBST.node 2229089415827 1 [(67, 1), (33269991281, 1)] (some 33269991281067) (NBST.leaf) (NBST.leaf)) (NBST.node 3049914365521 1 [(1489, 1), (6829, 1), (299941, 1)] (some 44661214906829) (NBST.leaf) (NBST.leaf))) (NBST.node 3515799096353 0 [(3769, 1), (932820137, 1)] none (NBST.node 3313046458319 3 [(13, 1), (47, 1), (97, 1), (55900357, 1)] (some 34155118127097) (NBST.leaf) (NBST.leaf)) (NBST.node 3852274423059 2 [(3, 2), (17, 1), (29, 2), (47, 1), (439, 1), (1451, 1)] (some 39527097459317) (NBST.leaf) (NBST.leaf)))) (NBST.node 34155118127097 2 [(3, 2), (11, 1), (19, 1), (14341, 1), (1266157, 1)] (some 417831810817437) (NBST.node 26971062491251 5 [(55673, 1), (484454987, 1)] (some 484454987055673) (NBST.node 6937107448433 0 [(3461, 1), (15647, 1), (128099, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 33269991281067 0 [(3, 1), (17, 1), (652352770217, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 39527097459317 1 [(13, 1), (211, 1), (43951, 1), (327869, 1)] (some 426229709273661) (NBST.node 35256786970869 5 [(3, 4), (6271, 1), (69409819, 1)] (some 435268974949081) (NBST.leaf) (NBST.leaf)) (NBST.node 44661214906829 0 [(17, 1), (2627130288637, 1)] none (NBST.leaf) (NBST.leaf))))

private def nSub31 : NBST :=
  NBST.node 5688467085164419 3 [(211, 1), (1236229, 1), (21807901, 1)] (some 211026959559645329) (NBST.node 435268974949081 4 [(7, 1), (13, 1), (4783175548891, 1)] (some 4783175548891091) (NBST.node 417831810817437 1 [(3, 2), (6221, 1), (7462748233, 1)] (some 4642575675749309) (NBST.node 130211312763181 0 [(13, 1), (193, 1), (1031, 1), (50337239, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.node 426229709273661 0 [(3, 1), (142076569757887, 1)] none (NBST.leaf) (NBST.leaf))) (NBST.node 4642575675749309 0 [(577, 1), (8046058363517, 1)] none (NBST.node 484454987055673 4 [(19, 1), (3947, 1), (21577, 1), (299393, 1)] (some 5688467085164419) (NBST.leaf) (NBST.leaf)) (NBST.node 4783175548891091 3 [(11, 1), (83, 1), (7211, 1), (726524137, 1)] (some 65836430726524137) (NBST.leaf) (NBST.leaf)))) (NBST.node 2390882957989789311 1 [(3, 3), (83, 1), (3001, 1), (355508889271, 1)] (some 26565366199886547909) (NBST.node 211026959559645329 2 [(239, 1), (761, 1), (1160260170551, 1)] (some 2390882957989789311) (NBST.node 65836430726524137 2 [(3, 2), (9473, 1), (772211439841, 1)] (some 731515896961379309) (NBST.leaf) (NBST.leaf)) (NBST.node 731515896961379309 1 [(13, 1), (251, 1), (598987, 1), (374273689, 1)] (some 7786831093942695939) (NBST.leaf) (NBST.leaf))) (NBST.node 26565366199886547909 0 [(3, 1), (19603, 1), (451722800929901, 1)] none (NBST.node 7786831093942695939 0 [(3, 3), (43, 1), (6707003526221099, 1)] none (NBST.leaf) (NBST.leaf)) (NBST.leaf)))

private def nRoot : NBST :=
  NBST.node 17061 1 [(3, 1), (11, 2), (47, 1)] (some 305687) (NBST.node 506 5 [(2, 1), (11, 1), (23, 1)] (some 11046) (NBST.node 62 12 [(2, 1), (31, 1)] (some 1062) (NBST.node 31 1 [(31, 1)] (some 1031) (NBST.node 16 7 [(2, 4)] (some 208) (nSub0) (nSub1)) (NBST.node 47 3 [(47, 1)] (some 1047) (nSub2) (nSub3))) (NBST.node 93 1 [(3, 1), (31, 1)] (some 1093) (NBST.node 78 9 [(2, 1), (3, 1), (13, 1)] (some 1078) (nSub4) (nSub5)) (NBST.node 109 0 [(109, 1)] none (nSub6) (nSub7)))) (NBST.node 1091 0 [(1091, 1)] none (NBST.node 1047 2 [(3, 1), (349, 1)] (some 30349) (NBST.node 1019 0 [(1019, 1)] none (nSub8) (nSub9)) (NBST.node 1073 3 [(29, 1), (37, 1)] (some 29037) (nSub10) (nSub11))) (NBST.node 11046 4 [(2, 1), (3, 1), (7, 1), (263, 1)] (some 140789) (NBST.node 1706 3 [(2, 1), (853, 1)] (some 20853) (nSub12) (nSub13)) (NBST.node 12704 7 [(2, 5), (397, 1)] (some 158808) (nSub14) (nSub15))))) (NBST.node 11012799 2 [(3, 1), (7, 2), (19, 1), (3943, 1)] (some 118290931) (NBST.node 230898 3 [(2, 1), (3, 1), (29, 1), (1327, 1)] (some 2654087) (NBST.node 70723 1 [(197, 1), (359, 1)] (some 1970359) (NBST.node 21505 8 [(5, 1), (11, 1), (17, 1), (23, 1)] (some 230935) (nSub16) (nSub17)) (NBST.node 170767 0 [(170767, 1)] none (nSub18) (nSub19))) (NBST.node 1846097 5 [(11, 3), (19, 1), (73, 1)] (some 19097163) (NBST.node 369061 1 [(7, 1), (11, 1), (4793, 1)] (some 4793077) (nSub20) (nSub21)) (NBST.node 3226909 0 [(7, 1), (460987, 1)] none (nSub22) (nSub23)))) (NBST.node 4185108867 0 [(3, 1), (2089, 1), (667801, 1)] none (NBST.node 138210919 3 [(7, 2), (11, 2), (23311, 1)] (some 1631770847) (NBST.node 30868474 5 [(2, 1), (7, 1), (13, 1), (169607, 1)] (some 339214091) (nSub24) (nSub25)) (NBST.node 1114513099 3 [(7, 1), (159216157, 1)] (some 15921615707) (nSub26) (nSub27))) (NBST.node 2065196793281 0 [(2065196793281, 1)] none (NBST.node 121521055313 7 [(7, 3), (103, 1), (3439697, 1)] (some 1685451530721) (nSub28) (nSub29)) (NBST.node 45316257709531 0 [(197, 1), (5419, 1), (42449117, 1)] none (nSub30) (nSub31)))))

set_option maxRecDepth 2048 in private lemma nSub0_ok : checkNodeTree pRoot nRoot nSub0 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub1_ok : checkNodeTree pRoot nRoot nSub1 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub2_ok : checkNodeTree pRoot nRoot nSub2 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub3_ok : checkNodeTree pRoot nRoot nSub3 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub4_ok : checkNodeTree pRoot nRoot nSub4 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub5_ok : checkNodeTree pRoot nRoot nSub5 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub6_ok : checkNodeTree pRoot nRoot nSub6 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub7_ok : checkNodeTree pRoot nRoot nSub7 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub8_ok : checkNodeTree pRoot nRoot nSub8 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub9_ok : checkNodeTree pRoot nRoot nSub9 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub10_ok : checkNodeTree pRoot nRoot nSub10 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub11_ok : checkNodeTree pRoot nRoot nSub11 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub12_ok : checkNodeTree pRoot nRoot nSub12 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub13_ok : checkNodeTree pRoot nRoot nSub13 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub14_ok : checkNodeTree pRoot nRoot nSub14 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub15_ok : checkNodeTree pRoot nRoot nSub15 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub16_ok : checkNodeTree pRoot nRoot nSub16 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub17_ok : checkNodeTree pRoot nRoot nSub17 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub18_ok : checkNodeTree pRoot nRoot nSub18 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub19_ok : checkNodeTree pRoot nRoot nSub19 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub20_ok : checkNodeTree pRoot nRoot nSub20 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub21_ok : checkNodeTree pRoot nRoot nSub21 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub22_ok : checkNodeTree pRoot nRoot nSub22 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub23_ok : checkNodeTree pRoot nRoot nSub23 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub24_ok : checkNodeTree pRoot nRoot nSub24 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub25_ok : checkNodeTree pRoot nRoot nSub25 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub26_ok : checkNodeTree pRoot nRoot nSub26 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub27_ok : checkNodeTree pRoot nRoot nSub27 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub28_ok : checkNodeTree pRoot nRoot nSub28 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub29_ok : checkNodeTree pRoot nRoot nSub29 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub30_ok : checkNodeTree pRoot nRoot nSub30 = true := by decide
set_option maxRecDepth 2048 in private lemma nSub31_ok : checkNodeTree pRoot nRoot nSub31 = true := by decide

private lemma check_nodes_ok : checkNodeTree pRoot nRoot nRoot = true := by
  conv_lhs => arg 3; unfold nRoot
  simp only [checkNodeTree, Bool.and_true, nSub0_ok, nSub1_ok, nSub2_ok, nSub3_ok, nSub4_ok, nSub5_ok, nSub6_ok, nSub7_ok, nSub8_ok, nSub9_ok, nSub10_ok, nSub11_ok, nSub12_ok, nSub13_ok, nSub14_ok, nSub15_ok, nSub16_ok, nSub17_ok, nSub18_ok, nSub19_ok, nSub20_ok, nSub21_ok, nSub22_ok, nSub23_ok, nSub24_ok, nSub25_ok, nSub26_ok, nSub27_ok, nSub28_ok, nSub29_ok, nSub30_ok, nSub31_ok]
  decide

lemma check_range_ok : (List.range' 1 100).all (fun n => (nbstLookup nRoot n).isSome) = true := by decide

end OMA.A365994H1

theorem OMA.solution : OMA.R_oeis_a365994_R1.H1 := by
  intro n hn100 hn1
  have hmem : n ∈ List.range' 1 100 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  have hsome := List.all_eq_true.mp OMA.A365994H1.check_range_ok n hmem
  rcases Option.isSome_iff_exists.mp hsome with ⟨depth, hdepth⟩
  exact OMA.A365994H1.checkNodeTree_sound OMA.A365994H1.check_pratt_ok OMA.A365994H1.check_nodes_ok depth n hdepth
