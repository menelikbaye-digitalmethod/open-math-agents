import OMAReductions.R_oeis_a401895_R1

/-!
A decimal word and its reversal determine each other's last digits from their
first digits. Track both prefixes and both suffixes. A product of twice the
word length consisting entirely of sixes satisfies 3xy + 2 = 2 · 10^(2L).
This supplies a size test and a congruence at every prefix length. The merged
all-fives proof in oeis-a401895.R1.H2 also uses both ends. For sixes one of
the two new digits is forced modulo ten, so there are only ten trials per state.

The four admissible lengths below 363 are 66, 165, 264 and 297. At half
length, including the middle digit in odd lengths, the blocks determine both
factors exactly. None of the four lengths works. Looking ahead 75 digits also
forces the first three six-digit blocks of each factor. After their leading
blocks 777000 and 858000, exactly one factor repeats its own leading block in
each of the next two positions, and the other has 000000.
-/

namespace OMA.R_oeis_a401895_R1_H3_R1

open OMA.S_oeis_a401895

lemma sixes_value (j : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate j 6) + 2 = 2 * 10 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega

lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2

lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]

/-- The first factor has a zero second block and its reversal repeats its leading block. -/
def H1 : Prop := ∀ (l x y : ℕ), 363 ≤ l →
  l % 297 ∈ ([0,66,165,264] : List ℕ) →
  (x / 10^(l-18), y / 10^(l-18)) ∈
    [(777_000_000_000_000_000, 858_000_858_000_858_000),
     (777_000_000_000_777_000, 858_000_858_000_000_000)] →
  (y = R x ∨ x = R y) → 3*x*y+2 ≠ 2*10^(2*l)

/-- The first factor repeats its leading block and its reversal has a zero second block. -/
def H2 : Prop := ∀ (l x y : ℕ), 363 ≤ l →
  l % 297 ∈ ([0,66,165,264] : List ℕ) →
  (x / 10^(l-18), y / 10^(l-18)) ∈
    [(777_000_777_000_000_000, 858_000_000_000_858_000),
     (777_000_777_000_777_000, 858_000_000_000_000_000)] →
  (y = R x ∨ x = R y) → 3*x*y+2 ≠ 2*10^(2*l)

/-- The low product fixes the second new digit once the first is chosen.
Here the suffixes end in 7 and 8, and 3 · 7 is 1 modulo 10. -/
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega

lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d] := by
  cases s with
  | nil => simp at he; omega
  | cons c t =>
    have hc := small c (by simp)
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at he
    simp [he]

lemma length_bound (l : ℕ) (test : ℕ → ℕ → Bool) (pos : 0 < l)
    (allowed : l % 297 ∈ ([0,66,165,264] : List ℕ))
    (found : ∀ i, i+1 ≤ l → l ≤ 2*(i+1) → test l (i+1) = true)
    (cert : test 66 33 = false ∧ test 165 83 = false ∧
            test 264 132 = false ∧ test 297 149 = false) : 363 ≤ l := by
  by_contra! shorter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  have lengths : l = 66 ∨ l = 165 ∨ l = 264 ∨ l = 297 := by omega
  obtain ⟨a,b,c,d⟩ := cert
  rcases lengths with rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (a.symm.trans (found 32 (by decide) (by decide)))
  · exact Bool.noConfusion (b.symm.trans (found 82 (by decide) (by decide)))
  · exact Bool.noConfusion (c.symm.trans (found 131 (by decide) (by decide)))
  · exact Bool.noConfusion (d.symm.trans (found 148 (by decide) (by decide)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
lemma classify (s : List ℕ) (small : ∀ x ∈ s, x < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (allowed : s.length % 297 ∈ ([0,66,165,264] : List ℕ))
    (product : 3*(Nat.ofDigits 10 s.reverse)*(Nat.ofDigits 10 s)+2 = 2*10^(2*s.length)) :
    363 ≤ s.length ∧
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18), Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      [(777_000_000_000_000_000, 858_000_858_000_858_000),
       (777_000_000_000_777_000, 858_000_858_000_000_000),
       (777_000_777_000_000_000, 858_000_000_000_858_000),
       (777_000_777_000_777_000, 858_000_000_000_000_000)] := by
  let x := Nat.ofDigits 10 s.reverse
  let y := Nat.ofDigits 10 s
  let l := s.length
  let block (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    (Nat.ofDigits 10 (s.take j).reverse, Nat.ofDigits 10 (s.reverse.take j).reverse,
     Nat.ofDigits 10 (s.take j), Nat.ofDigits 10 (s.reverse.take j))
  let branch (k : ℕ) (S : List (ℕ × ℕ × ℕ × ℕ)) :=
    let B := 10^k
    let target := 2*(10*B)^2
    S.flatMap fun (u,v,a,b) =>
      let carry := (3*a*b+2)/B
      (List.range 10).filterMap fun c =>
        let d := (9*(carry+4*c))%10
        let U := 10*u+c
        let V := 10*v+d
        if 3*U*V < target && target ≤ 3*(U+1)*(V+1)
        then some (U,V,a+B*c,b+B*d) else none
  -- Group the finite checks so each kernel computation can release its memory.
  let group (p : ℕ × ℕ × ℕ × ℕ) := (p.1 + 13*p.2.1) % 31
  let slot : Fin 31 := ⟨group (block 54), Nat.mod_lt _ (by decide)⟩
  let select (q : Fin 31) (k : ℕ) (S : List (ℕ × ℕ × ℕ × ℕ)) :=
    if k = 54 then S.filter (fun p => group p == q.val) else S
  let pool (q : Fin 31) (k : ℕ) := (List.range' 1 (k-1)).foldl
    (fun S j => branch j (select q j S)) [(7,8,7,8)]
  have bounds (k : ℕ) (hk : k ≤ l) :
      let (u,v,a,b) := block k
      let P := 10^(l-k)
      u*P ≤ x ∧ x < (u+1)*P ∧ v*P ≤ y ∧ y < (v+1)*P ∧
      y ≡ a [MOD 10^k] ∧ x ≡ b [MOD 10^k] := by
    have one := ends s small k hk
    have other := ends s.reverse (fun i hi => small i (List.mem_reverse.mp hi)) k
      (by simpa [l] using hk)
    simp only [List.reverse_reverse, List.length_reverse] at other
    exact ⟨one.2.1, one.2.2, other.2.1, other.2.2, one.1, other.1⟩
  have tests (k : ℕ) (hk : k ≤ l) :
      let (u,v,a,b) := block k
      3*u*v < 2*(10^k)^2 ∧ 2*(10^k)^2 ≤ 3*(u+1)*(v+1) ∧
      (3*a*b+2) % (10^k) = 0 := by
    obtain ⟨hu,hu',hv,hv',ha,hb⟩ := bounds k hk
    apply prefix_tests (10^k) (10^(l-k)) x y _ _ _ _ (by positivity) _ hu hu' hv hv' ha hb
    rw [← pow_add, Nat.add_sub_of_le hk, ← pow_mul]
    simpa only [Nat.mul_comm l 2] using product
  have mem : ∀ i : ℕ, i+1 ≤ l → block (i+1) ∈ pool slot (i+1) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h := first_digit small (by decide : 0 < 7) h7
      have h' := first_digit (fun z hz => small z (List.mem_reverse.mp hz)) (by decide : 0 < 8) h8
      simp [block, pool, h, h']
    | succ i ih =>
      intro hkl
      let k := i+1
      have hk : k < s.length := hkl
      have hkr : k < s.reverse.length := by simpa using hk
      let c := s[k]
      let d := s.reverse[k]
      have hc : c < 10 := small c (List.getElem_mem ..)
      have hd : d < 10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
      let u := (block k).1
      let v := (block k).2.1
      let a := (block k).2.2.1
      let b := (block k).2.2.2
      have extend : block (k+1) = (10*u+c,10*v+d,a+10^k*c,b+10^k*d) := by
        obtain ⟨h₁,h₂⟩ := prefix_extend s k hk
        obtain ⟨h₃,h₄⟩ := prefix_extend s.reverse k hkr
        simp only [block, h₁, h₂, h₃, h₄, u, v, a, b, c, d]
      have ht := tests (k+1) hkl
      rw [extend] at ht
      simp only [pow_succ' (10 : ℕ) k] at ht
      have base : 10 ∣ 10^k := dvd_pow_self _ (by dsimp [k]; omega)
      obtain ⟨_,_,_,_,ha,hb⟩ := bounds k hk.le
      have lowA : a % 10 = 7 := Eq.trans (show a % 10 = y % 10 from (ha.of_dvd base).symm) h7
      have lowB : b % 10 = 8 := Eq.trans (show b % 10 = x % 10 from (hb.of_dvd base).symm) h8
      have determined := forced_digit (by positivity : 0 < 10^k) base lowA lowB hd ht.2.2
      have parent := ih (show k ≤ l from hk.le)
      have retained : block k ∈ select slot k (pool slot k) := by
        by_cases e : k = 54
        · rw [show select slot k (pool slot k) =
              (pool slot k).filter (fun p => group p == slot.val) by simp [select, e]]
          exact List.mem_filter.mpr ⟨parent, by rw [e]; exact beq_self_eq_true _⟩
        · simpa only [select, if_neg e] using parent
      have fold : pool slot (k+1) = branch k (select slot k (pool slot k)) := by
        simp [pool, k, List.range'_concat, List.foldl_append]
        rw [Nat.add_comm 1 i]
      change block (k+1) ∈ pool slot (k+1)
      rw [fold, extend]
      apply List.mem_flatMap.mpr
      refine ⟨block k, retained, List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩⟩
      change (if decide (3*(10*u+c)*(10*v+_) < _) && decide (_ ≤ 3*(10*u+c+1)*(10*v+_+1))
        then some (10*u+c,10*v+_,a+10^k*c,b+10^k*_) else none) = some _
      rw [← determined]
      simp [ht.1, ht.2.1]
  -- As soon as the ends overlap, each complete factor is determined.
  let fits (length k : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
    let h := 10^(length-k)
    let (u,v,a,b) := p
    3*(u*h+b%h)*(v*h+a%h)+2 == 2*10^(2*length)
  have found (i : ℕ) (hk : i+1 ≤ l) (cover : l ≤ 2*(i+1)) :
      (pool slot (i+1)).any (fits l (i+1)) = true := by
    let k := i+1
    let P := 10^(l-k)
    obtain ⟨hu,hu',hv,hv',ha,hb⟩ := bounds k hk
    have divide : P ∣ 10^k := pow_dvd_pow _ (by dsimp [k]; omega)
    have dx : x / P = (block k).1 := Nat.div_eq_of_lt_le hu hu'
    have dy : y / P = (block k).2.1 := Nat.div_eq_of_lt_le hv hv'
    have rx : x % P = (block k).2.2.2 % P := hb.of_dvd divide
    have ry : y % P = (block k).2.2.1 % P := ha.of_dvd divide
    have getX : (block k).1*P + (block k).2.2.2 % P = x := by
      rw [← rx, ← dx, Nat.mul_comm, Nat.div_add_mod]
    have getY : (block k).2.1*P + (block k).2.2.1 % P = y := by
      rw [← ry, ← dy, Nat.mul_comm, Nat.div_add_mod]
    refine List.any_eq_true.mpr ⟨block k, mem i hk, ?_⟩
    apply beq_iff_eq.mpr
    change 3*((block k).1*P+_)*((block k).2.1*P+_)+2 = _
    rw [getX, getY]
    exact product
  have hlpos : 0 < l := by
    by_contra! h
    have hnil : s = [] := List.length_eq_zero_iff.mp (show s.length = 0 by omega)
    simp [hnil] at h7
  have long : 363 ≤ l := by
    apply length_bound l (fun L k => (pool slot k).any (fits L k)) hlpos allowed found
    suffices checked : ∀ q : Fin 31,
        (pool q 33).any (fits 66 33) = false ∧ (pool q 83).any (fits 165 83) = false ∧
        (pool q 132).any (fits 264 132) = false ∧ (pool q 149).any (fits 297 149) = false
      from checked slot
    intro q
    fin_cases q <;> dsimp only [pool, fits, branch, select, group] <;> decide +kernel
  -- At depth 75, all surviving states have one of four 18-digit prefix pairs.
  let profiles : List (ℕ × ℕ) :=
    [(777_000_000_000_000_000, 858_000_858_000_858_000),
       (777_000_000_000_777_000, 858_000_858_000_000_000),
       (777_000_777_000_000_000, 858_000_000_000_858_000),
       (777_000_777_000_777_000, 858_000_000_000_000_000)]
  have profile_check (q : Fin 31) : (pool q 75).all (fun p =>
      decide ((p.1 / 10^57, p.2.1 / 10^57) ∈ profiles)) = true := by
    fin_cases q <;> dsimp only [pool, branch, select, group, profiles] <;> decide +kernel
  have observed := List.all_eq_true.mp (profile_check slot) (block 75) (mem 74 (by omega))
  have projected := of_decide_eq_true observed
  obtain ⟨hu,hu',hv,hv',_,_⟩ := bounds 75 (by omega)
  have dx : x / 10^(l-75) = (block 75).1 := Nat.div_eq_of_lt_le hu hu'
  have dy : y / 10^(l-75) = (block 75).2.1 := Nat.div_eq_of_lt_le hv hv'
  change ((block 75).1 / 10^57, (block 75).2.1 / 10^57) ∈ profiles at projected
  rw [← dx, ← dy, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add,
      show l-75+57 = l-18 by omega] at projected
  exact ⟨long, projected⟩

/-- Unconditional bound and leading digits for any even-length all-sixes product. -/
lemma all_sixes (n l : ℕ) (hn : 0 < n) (hl : 0 < l)
    (digits : Nat.digits 10 (n * R n) = List.replicate (2*l) 6) :
    363 ≤ l ∧ ∃ x y : ℕ, ((x = n ∧ y = R n) ∨ (x = R n ∧ y = n)) ∧
      (x / 10^(l-18), y / 10^(l-18)) ∈
      [(777_000_000_000_000_000, 858_000_858_000_858_000),
       (777_000_000_000_777_000, 858_000_858_000_000_000),
       (777_000_777_000_000_000, 858_000_000_000_858_000),
       (777_000_777_000_777_000, 858_000_000_000_000_000)] := by
  obtain ⟨len, endpoints⟩ := OMA.R_oeis_a401895_R1.even_endpoints n 6 l hn hl
    (by decide) (by decide) digits
  rcases endpoints with ⟨impossible, _⟩ | ⟨_, endpoints⟩
  · contradiction
  have allowed := OMA.R_oeis_a401895_R1.sixes_digit_lengths n l digits
  let s := Nat.digits 10 n
  change l = s.length at len
  have eqn : 3*n*(R n)+2 = 2*10^(2*l) := by
    have h := sixes_value (2*l)
    have hv := congrArg (Nat.ofDigits (10 : ℕ)) digits
    rw [Nat.ofDigits_digits] at hv
    rw [← hv, ← Nat.mul_assoc] at h
    exact h
  have small : ∀ t ∈ s, t < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have forward : Nat.ofDigits 10 s = n := Nat.ofDigits_digits _ _
  have backward : Nat.ofDigits 10 s.reverse = R n := rfl
  rcases endpoints with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have swapped : 3*(R n)*n+2 = 2*10^(2*l) := by rwa [Nat.mul_right_comm 3]
    have result := classify s small (by rwa [forward]) (by rwa [backward])
        (by simpa only [← len] using allowed) (by simpa only [forward, backward, ← len] using swapped)
    simp only [← len, forward, backward] at result
    exact ⟨result.1, R n, n, Or.inr ⟨rfl,rfl⟩, result.2⟩
  · have result := classify s.reverse (fun t h => small t (List.mem_reverse.mp h))
        (by rwa [backward]) (by rwa [List.reverse_reverse, forward])
        (by simpa only [List.length_reverse, ← len] using allowed)
        (by simpa only [List.reverse_reverse, forward, backward, List.length_reverse, ← len] using eqn)
    simp only [List.length_reverse, List.reverse_reverse, ← len, forward, backward] at result
    exact ⟨result.1, n, R n, Or.inl ⟨rfl,rfl⟩, result.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a401895_R1.H3 := by
  intro first second n
  dsimp only
  intro hn allowed _ digits
  let l := (Nat.digits 10 n).length
  have hl : 0 < l := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  obtain ⟨long,x,y,orientation,hp⟩ := all_sixes n l (by omega) hl digits
  have v := congrArg (Nat.ofDigits (10 : ℕ)) digits
  rw [Nat.ofDigits_digits] at v
  have eqn := sixes_value (2*l)
  rw [← v, ← Nat.mul_assoc] at eqn
  have pair : (y = R x ∨ x = R y) ∧ 3*x*y+2 = 2*10^(2*l) := by
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Or.inl rfl, eqn⟩
    · exact ⟨Or.inr rfl, by rwa [Nat.mul_right_comm 3]⟩
  rcases List.mem_append.mp (show _ ∈ [(777_000_000_000_000_000, 858_000_858_000_858_000), (777_000_000_000_777_000, 858_000_858_000_000_000)] ++
        [(777_000_777_000_000_000, 858_000_000_000_858_000), (777_000_777_000_777_000, 858_000_000_000_000_000)] from hp) with h | h
  · exact first l x y long allowed h pair.1 pair.2
  · exact second l x y long allowed h pair.1 pair.2

end OMA.R_oeis_a401895_R1_H3_R1
