import OMAStatements.S_oeis_a346391

namespace OMA.P_oeis_a346391

open OMA.S_oeis_a346391

private def path (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => s * q + path q qs

private def route (s z : ℕ) : List ℕ → ℕ
  | [] => s * z
  | q :: qs => s * q + route q z qs

private def body (s : ℕ) (ls : List ℕ) (k : ℕ) : List ℕ :=
  match ls with
  | [] => List.range' (s + 1) k
  | x :: xs => (List.range' (s + 1) x).reverse ++ (s + x + 1) :: body (s + x + 1) xs k

private theorem route_end (s z x : ℕ) (qs : List ℕ) :
    route s z (qs ++ [x]) = route s x qs + x * z := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append, route, ih, Nat.add_assoc]

private theorem route_reverse (s z : ℕ) (qs : List ℕ) :
    route s z qs.reverse = route z s qs := by
  induction qs generalizing s z with
  | nil => simp [route, Nat.mul_comm]
  | cons q qs ih =>
    rw [List.reverse_cons, route_end, ih, route, Nat.add_comm, Nat.mul_comm q z]

private theorem path_attach (s z : ℕ) (qs rest : List ℕ) :
    path s (qs ++ z :: rest) = route s z qs + path z rest := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append, path, route, ih, Nat.add_assoc]

private theorem block_drop (s x : ℕ) (hp : 0 < x) :
    route s (s + x + 1) (List.range' (s + 1) x).reverse + (x * x - 1) =
    route s (s + x + 1) (List.range' (s + 1) x) := by
  rw [route_reverse]
  rcases x with _ | _ | j
  · omega
  · simp [List.range'_succ, route, Nat.mul_comm, Nat.add_comm]
  · rw [List.range'_succ, List.range'_concat]
    simp only [route, route_end, Nat.one_mul]
    have := Nat.sub_add_cancel (show 1 ≤ (j + 1 + 1) * (j + 1 + 1) by nlinarith)
    nlinarith

private theorem range_parts (s x k : ℕ) :
    List.range' (s + 1) (x + 1 + k) =
      List.range' (s + 1) x ++ (s + x + 1) :: List.range' (s + x + 1 + 1) k := by
  have hr := List.range'_append_1 (s := s + 1) (m := x) (n := k + 1)
  rw [List.range'_succ] at hr
  simpa only [show x + 1 + k = x + (k + 1) by omega, show s + 1 + x = s + x + 1 by omega] using hr.symm

private theorem body_sum (s : ℕ) (ls : List ℕ) (k : ℕ) (hp : ∀ x ∈ ls, 0 < x) :
    path s (body s ls k) + (ls.map (fun x => x * x - 1)).sum =
    path s (List.range' (s + 1) ((ls.map (· + 1)).sum + k)) := by
  induction ls generalizing s with
  | nil => simp [body]
  | cons x xs ih =>
    have hbd := block_drop s x (hp x (by simp))
    have hj := ih (s + x + 1) (fun y hy => hp y (by simp [hy]))
    simp only [body, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc (x + 1), range_parts, path_attach, path_attach]
    omega

private theorem body_perm (s : ℕ) (ls : List ℕ) (k : ℕ) :
    (body s ls k).Perm (List.range' (s + 1) ((ls.map (· + 1)).sum + k)) := by
  induction ls generalizing s with
  | nil => simp [body]
  | cons x xs ih =>
    simp only [body, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc (x + 1), range_parts]
    exact (List.reverse_perm _).append ((ih (s + x + 1)).cons _)

private theorem body_last (s : ℕ) (ls : List ℕ) (k : ℕ) (hk : 0 < k) :
    (body s ls k).getLast? = some (s + (ls.map (· + 1)).sum + k) := by
  induction ls generalizing s with
  | nil => simp [body, List.getLast?_range', Nat.ne_of_gt hk, Nat.add_right_comm]
  | cons x xs ih =>
    simp [body, List.getLast?_cons, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem body_succ (s : ℕ) (ls : List ℕ) (k : ℕ) :
    body s ls (k + 1) = body s ls k ++ [s + (ls.map (· + 1)).sum + k + 1] := by
  induction ls generalizing s with
  | nil =>
    simp only [body, List.map_nil, List.sum_nil, Nat.add_zero, List.range'_concat]
    congr 2; omega
  | cons x xs ih =>
    simp only [body, List.map_cons, List.sum_cons, List.append_assoc, List.cons_append]
    rw [ih (s + x + 1)]
    congr 4; omega

private theorem plain_path (s k : ℕ) :
    3 * path s (List.range' (s + 1) k) + s ^ 3 + (s + k) = (s + k) ^ 3 + s := by
  induction k generalizing s with
  | zero => simp [path]
  | succ k ih => simp only [List.range'_succ, path]; nlinarith [ih (s + 1)]

private theorem zip_chain (u : ℕ) (t : List ℕ) :
    (((u :: t).zip t).map (fun xy => xy.1 * xy.2)).sum = path u t := by
  induction t generalizing u with
  | nil => rfl
  | cons v t ih => exact congrArg (u * v + ·) (ih v)

private theorem board_positive (n : ℕ) (p : List ℕ) (hp : p.Perm (List.range' 1 n))
    (hend : p.getLast? = some n)
    (horient : p.head?.getD 0 < (p[n - 2]?).getD 0)
    (hmod : cyclicProductSum p % n ^ 2 = 0) : 0 < a n :=
  List.length_pos_of_mem (List.mem_filter.mpr
    ⟨List.mem_permutations'.mpr hp, decide_eq_true ⟨hend, horient, hmod⟩⟩)

private theorem permit (n : ℕ) (hn : 5 < n) (p : List ℕ) (hp : p.Perm (List.range' 1 n))
    (hhead : p.head? = some 1) (hend : p.getLast? = some n)
    (hmod : cyclicProductSum p % n ^ 2 = 0) : 0 < a n := by
  have hl : p.length = n := by simpa using hp.length_eq
  have hi : n - 2 < p.length := by omega
  have hm := (List.mem_range'_1.mp (hp.mem_iff.mp (List.getElem_mem hi))).1
  have hd : p.Nodup := hp.nodup_iff.mpr (List.nodup_range' 1)
  have he : p[0]? = some 1 := by simpa only [List.head?_eq_getElem?] using hhead
  have hnq := List.nodup_iff_getElem?_ne_getElem?.mp hd 0 (n - 2) (by omega) hi
  rw [he, getElem?_pos p (n - 2) hi] at hnq
  apply board_positive n p hp hend _ hmod
  rw [hhead, getElem?_pos p (n - 2) hi]
  simp only [Option.getD_some, ne_eq, Option.some.injEq] at hnq ⊢
  omega

private theorem finish_path (n : ℕ) (hn : 5 < n) (t : List ℕ)
    (hperm : t.Perm (List.range' 2 (n - 1)))
    (hlast : t.getLast? = some n)
    (hdrop : path 1 t + ((n % 3) * n ^ 2 + 2 * n) / 3 = path 1 (List.range' 2 (n - 1))) :
    0 < a n := by
  have perm : (1 :: t).Perm (List.range' 1 n) := by
    have h := hperm.cons 1
    rwa [show 1 :: List.range' 2 (n - 1) = List.range' 1 n by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, List.range'_succ]] at h
  have last : (1 :: t).getLast? = some n := by rw [List.getLast?_cons, hlast]; simp
  apply permit n hn (1 :: t) perm rfl last
  have z : cyclicProductSum (1 :: t) = path 1 t + n := by
    simp only [cyclicProductSum, List.tail_cons, zip_chain, last, List.head?_cons,
      Option.getD_some, Nat.mul_one]
  have hbase := plain_path 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, show (1 : ℕ) + 1 = 2 by rfl] at hbase
  have split : n ^ 3 + 2 * n = 3 * ((n / 3) * n ^ 2) + ((n % 3) * n ^ 2 + 2 * n) := by
    calc n ^ 3 + 2 * n = n * n ^ 2 + 2 * n := by ring
      _ = (n % 3 + 3 * (n / 3)) * n ^ 2 + 2 * n := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have val : path 1 t + n = (n / 3) * n ^ 2 := by omega
  rw [z, val]; simp

private theorem plan_solution (n : ℕ) (hn : 5 < n) (ls : List ℕ) (hp : ∀ x ∈ ls, 0 < x)
    (hw : (ls.map (· + 1)).sum + 2 ≤ n)
    (hr : (ls.map (fun x => x * x - 1)).sum = ((n % 3) * n ^ 2 + 2 * n) / 3) : 0 < a n := by
  let w := (ls.map (· + 1)).sum
  let k := n - (1 + w)
  have hwk : w + k = n - 1 := by omega
  refine finish_path n hn (body 1 ls k) ?_ ?_ ?_
  · have h := body_perm 1 ls k
    rwa [show (1 : ℕ) + 1 = 2 by rfl, show (ls.map (· + 1)).sum + k = n - 1 from hwk] at h
  · have h := body_last 1 ls k (by omega)
    rwa [show 1 + (ls.map (· + 1)).sum + k = n by omega] at h
  · have h := body_sum 1 ls k hp
    rwa [show (1 : ℕ) + 1 = 2 by rfl, show (ls.map (· + 1)).sum + k = n - 1 from hwk, hr] at h

private theorem nested_plan_solution (n L : ℕ) (hn : 5 < n) (ls : List ℕ) (hp : ∀ x ∈ ls, 0 < x)
    (hL : L + 2 ≤ n) (hw : (ls.map (· + 1)).sum + 2 ≤ L)
    (hr : (L * L - 1) + (ls.map (fun x => x * x - 1)).sum = ((n % 3) * n ^ 2 + 2 * n) / 3) :
    0 < a n := by
  let w := (ls.map (· + 1)).sum
  let ki := L - 2 - w
  let ko := n - (L + 2)
  let q := (2 :: body 2 ls (ki + 1)).reverse
  let t := q ++ (L + 2) :: List.range' (L + 3) ko
  have hqperm : q.Perm (List.range' 2 L) := by
    have hb := body_perm 2 ls (ki + 1)
    rw [show w + (ki + 1) = L - 1 by omega] at hb
    have h2 := hb.cons 2
    rw [show 2 :: List.range' 3 (L - 1) = List.range' 2 L by
      conv_rhs => rw [show L = (L - 1) + 1 by omega, List.range'_succ]] at h2
    exact (List.reverse_perm _).trans h2
  have htperm : t.Perm (List.range' 2 (n - 1)) := by
    rw [show n - 1 = L + 1 + ko by omega, range_parts 1 L ko]
    simp only [show (1 : ℕ) + 1 = 2 by rfl, show 1 + L + 1 = L + 2 by omega,
      show L + 2 + 1 = L + 3 by omega]
    exact hqperm.append (List.Perm.refl _)
  have htlast : t.getLast? = some n := by
    simp only [t, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rcases hko : ko with _ | m
    · simp [show L + 2 = n by omega]
    · rw [List.getLast?_cons, List.getLast?_range']
      simp [show L + 3 + m = n by omega]
  have hroute : route 1 (L + 2) q + ((L * L - 1) + (ls.map (fun x => x * x - 1)).sum) =
      route 1 (L + 2) (List.range' 2 L) := by
    have hq1 : route 1 (L + 2) q = (L + 2) * 2 + path 2 (body 2 ls (ki + 1)) + (L + 1) := by
      rw [show q = (2 :: body 2 ls (ki + 1)).reverse from rfl, route_reverse, route,
        body_succ 2 ls ki, show 2 + w + ki + 1 = L + 1 by omega, route_end]
      have hpa := path_attach 2 (L + 1) (body 2 ls ki) []
      simp only [path, Nat.add_zero] at hpa
      rw [hpa, Nat.mul_one]
      omega
    have hstd : route 1 (L + 2) (List.range' 2 L) =
        2 + path 2 (List.range' 3 (L - 1)) + (L + 1) * (L + 2) := by
      have hL2 : 2 ≤ L := by omega
      have hsplit : List.range' 2 L = 2 :: (List.range' 3 (L - 2) ++ [L + 1]) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, List.range'_succ,
          show L - 1 = (L - 2) + 1 by omega, List.range'_concat]
        simp [show 3 + (L - 2) = L + 1 by omega]
      rw [hsplit, route, route_end]
      have hpa := path_attach 2 (L + 1) (List.range' 3 (L - 2)) []
      simp only [path, Nat.add_zero] at hpa
      rw [show List.range' 3 (L - 1) = List.range' 3 (L - 2) ++ [L + 1] by
        conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, List.range'_concat]
        simp [show 3 + (L - 2) = L + 1 by omega], hpa]
      omega
    have hbs := body_sum 2 ls (ki + 1) hp
    rw [show w + (ki + 1) = L - 1 by omega] at hbs
    have hL2 : 2 ≤ L := by omega
    have hL1 : 1 ≤ L * L := by nlinarith only [hL2]
    have hsub := Nat.sub_add_cancel hL1
    nlinarith only [hq1, hstd, hbs, hsub]
  refine finish_path n hn t htperm htlast ?_
  rw [show n - 1 = L + 1 + ko by omega, range_parts 1 L ko, path_attach, path_attach, ← hr]
  simp only [show 1 + 1 = 2 by rfl, show 1 + L + 1 = L + 2 by omega,
    show L + 2 + 1 = L + 3 by omega]
  omega

private theorem positive_squares (zs : List ℕ) :
    let us := zs.filter (0 < ·)
    us.length ≤ zs.length ∧
    (us.map (· + 1)).sum ≤ zs.sum + us.length ∧
    (us.map (fun j => j * j - 1)).sum + us.length = (zs.map (fun j => j * j)).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false,
        List.length_cons, List.map_cons, List.sum_cons, zero_mul, zero_add] at ih ⊢
      exact ⟨by omega, ih.2.1, ih.2.2⟩
    · have hp : 0 < z := by omega
      have hs : 1 ≤ z * z := Nat.mul_pos hp hp
      simp only [List.filter_cons, decide_eq_true hp, if_true, List.length_cons,
        List.map_cons, List.sum_cons] at ih ⊢
      exact ⟨by omega, by omega, by omega⟩

private theorem fill_units (k : ℕ) (hk : k ≤ 4) :
    ∃ us : List ℕ, (∀ x ∈ us, 0 < x) ∧ (us.map (· + 1)).sum ≤ 13 ∧
      (us.map (fun x => x * x - 1)).sum = 14 + k := by
  interval_cases k
  · exact ⟨[3, 2, 2], by simp, by decide, by decide⟩
  · exact ⟨[4], by simp, by decide, by decide⟩
  · exact ⟨[3, 3], by simp, by decide, by decide⟩
  · exact ⟨[3, 2, 2, 2], by simp, by decide, by decide⟩
  · exact ⟨[4, 2], by simp, by decide, by decide⟩

private theorem large_solution (n : ℕ) (hn : 62 ≤ n) : 0 < a n := by
  set R := ((n % 3) * n ^ 2 + 2 * n) / 3
  have h3R : 3 * R = (n % 3) * n ^ 2 + 2 * n := by
    have hdiv : 3 ∣ (n % 3) * n ^ 2 + 2 * n := by
      have hdm := Nat.div_add_mod n 3
      rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h | h | h
      · rw [h]; exact ⟨2 * (n / 3), by omega⟩
      · rw [h]; exact ⟨3 * (n / 3) ^ 2 + 4 * (n / 3) + 1, by nlinarith only [hdm, h]⟩
      · rw [h]; exact ⟨6 * (n / 3) ^ 2 + 10 * (n / 3) + 4, by nlinarith only [hdm, h]⟩
    exact Nat.mul_div_cancel' hdiv
  have hR40 : 40 ≤ R := by
    have : 2 * n ≤ 3 * R := by omega
    omega
  set L := Nat.sqrt (R - 13)
  set t := R - 13 - L * L
  have hR13 : R - 13 + 13 = R := by omega
  have hlo : L * L ≤ R - 13 := Nat.sqrt_le _
  have hhi : R - 13 < (L + 1) * (L + 1) := Nat.lt_succ_sqrt _
  have hLt : L * L + t = R - 13 := by omega
  have hL5 : 5 ≤ L := by
    by_contra! h
    have : L + 1 ≤ 5 := by omega
    nlinarith only [hR40, hR13, hhi, this]
  have ht2L : t ≤ 2 * L := by nlinarith only [hLt, hhi]
  obtain ⟨u1, u2, u3, u4, hsq⟩ := Nat.sum_four_squares t
  have h4b : (u1 + u2 + u3 + u4) * (u1 + u2 + u3 + u4) ≤ 4 * t := by
    have h : ((u1 : ℤ) + u2 + u3 + u4) ^ 2 ≤ 4 * ((u1 : ℤ) ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
      nlinarith only [sq_nonneg ((u1 : ℤ) - u2), sq_nonneg ((u1 : ℤ) - u3), sq_nonneg ((u1 : ℤ) - u4),
        sq_nonneg ((u2 : ℤ) - u3), sq_nonneg ((u2 : ℤ) - u4), sq_nonneg ((u3 : ℤ) - u4)]
    have h' : (u1 + u2 + u3 + u4) * (u1 + u2 + u3 + u4) ≤
        4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by exact_mod_cast (by linarith only [h, sq ((u1 : ℤ) + u2 + u3 + u4)])
    rwa [hsq] at h'
  let zs : List ℕ := [u1, u2, u3, u4]
  let us := zs.filter (0 < ·)
  obtain ⟨hlen, hcost, hdrop⟩ := positive_squares zs
  change us.length ≤ 4 at hlen
  change (us.map (· + 1)).sum ≤ zs.sum + us.length at hcost
  change (us.map (fun j => j * j - 1)).sum + us.length = (zs.map (fun j => j * j)).sum at hdrop
  have hzsum : zs.sum = u1 + u2 + u3 + u4 := by simp [zs, Nat.add_assoc]
  have hzsq : (zs.map (fun j => j * j)).sum = t := by simpa [zs, pow_two, Nat.add_assoc] using hsq
  rw [hzsum] at hcost; rw [hzsq] at hdrop
  obtain ⟨pads, hpp, hpc, hps⟩ := fill_units us.length hlen
  have hpos_up : ∀ v ∈ us ++ pads, 0 < v := fun v hv => by
    rcases List.mem_append.mp hv with hu | hp'
    · simpa [us] using (List.mem_filter.mp hu).2
    · exact hpp v hp'
  have hsum_up : ((us ++ pads).map (fun x => x * x - 1)).sum = t + 14 := by
    simp only [List.map_append, List.sum_append]; omega
  have hw_up : ((us ++ pads).map (· + 1)).sum ≤ u1 + u2 + u3 + u4 + 17 := by
    simp only [List.map_append, List.sum_append]; omega
  have hLsq1 : L * L - 1 + (t + 14) = R := by
    have : 1 ≤ L * L := by nlinarith only [hL5]
    omega
  by_cases hmod0 : n % 3 = 0
  · have h3R0 : 3 * R = 2 * n := by rw [hmod0, zero_mul, zero_add] at h3R; exact h3R
    have h4L : 4 * L ≤ n := by nlinarith only [hn, h3R0, hlo, hR13]
    have h4S : 4 * (u1 + u2 + u3 + u4) ≤ n := by nlinarith only [hn, h4L, ht2L, h4b]
    refine plan_solution n (by omega) (L :: (us ++ pads)) ?_ ?_ ?_
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · exact hpos_up v hv
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons, hsum_up]; exact hLsq1
  · have hm12 : 1 ≤ n % 3 ∧ n % 3 ≤ 2 := by omega
    have hRlo : n ^ 2 + 2 * n ≤ 3 * R := by
      have := Nat.mul_le_mul_right (n ^ 2) hm12.1
      omega
    have hRhi : 3 * R ≤ 2 * n ^ 2 + 2 * n := by
      have := Nat.mul_le_mul_right (n ^ 2) hm12.2
      omega
    have hLhi : L + 2 ≤ n := by nlinarith only [hn, hRhi, hlo, hR13]
    have hL36 : 36 ≤ L := by
      by_contra! h
      have : L + 1 ≤ 36 := by omega
      nlinarith only [hn, hRlo, hhi, this, hR13]
    have hSL : u1 + u2 + u3 + u4 + 19 ≤ L := by nlinarith only [hL36, ht2L, h4b]
    exact nested_plan_solution n L (by omega) (us ++ pads) hpos_up hLhi (by omega) (by rw [hsum_up]; exact hLsq1)

private def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, m => if (k + 1) * (k + 1) ≤ m then isqrtAux fuel (k + 1) m else k

private def isqrt55 (m : ℕ) : ℕ := isqrtAux 55 0 m

private def badRem (r : ℕ) : Bool :=
  r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 10 || r == 13

private def pickX : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x + 1, r =>
    if x + 1 < 2 then 0
    else if (x + 1) * (x + 1) - 1 ≤ r && !badRem (r - ((x + 1) * (x + 1) - 1)) then x + 1
    else pickX x r

private def greedyAux : ℕ → ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, r, _, _ => if r == 0 then some [] else none
  | fuel + 1, r, maxW, d0 =>
    if r == 0 then some []
    else if badRem r then none
    else
      let x0 := isqrt55 (r + 1) - d0
      let x := pickX x0 r
      if x < 2 || x + 1 > maxW then none
      else match greedyAux fuel (r - (x * x - 1)) (maxW - (x + 1)) 0 with
        | some xs => some (x :: xs)
        | none => none

private def tryGreedy (r maxW : ℕ) : Option (List ℕ) :=
  (greedyAux 20 r maxW 0).orElse fun _ =>
  (greedyAux 20 r maxW 1).orElse fun _ =>
  (greedyAux 20 r maxW 2).orElse fun _ =>
  greedyAux 20 r maxW 3

private def findNestedAux : ℕ → ℕ → ℕ → Option (ℕ × List ℕ)
  | 0, _, _ => none
  | L + 1, R, _ =>
    if L + 1 < 2 then none
    else if (L + 1) * (L + 1) - 1 ≤ R then
      match tryGreedy (R - ((L + 1) * (L + 1) - 1)) (L - 1) with
      | some ls => some (L + 1, ls)
      | none => findNestedAux L R 0
    else findNestedAux L R 0

private def smallPerm : ℕ → List ℕ
  | 6 => [2, 4, 1, 3, 5, 6]
  | 7 => [3, 6, 2, 5, 1, 4, 7]
  | 8 => [1, 7, 3, 4, 6, 5, 2, 8]
  | 10 => [7, 2, 4, 1, 9, 3, 6, 5, 8, 10]
  | 13 => [4, 5, 11, 7, 3, 9, 6, 1, 2, 8, 12, 10, 13]
  | 14 => [9, 10, 3, 13, 7, 1, 5, 8, 4, 2, 12, 6, 11, 14]
  | 15 => [10, 4, 12, 5, 11, 8, 1, 9, 6, 3, 14, 2, 7, 13, 15]
  | 16 => [3, 12, 5, 6, 9, 10, 8, 4, 15, 11, 2, 7, 14, 1, 13, 16]
  | 19 => [4, 13, 1, 2, 14, 5, 6, 10, 9, 18, 3, 15, 16, 17, 11, 12, 7, 8, 19]
  | _ => []

private def checkSmall (n : ℕ) : Bool :=
  if n ≤ 5 then true
  else
    let R := ((n % 3) * n ^ 2 + 2 * n) / 3
    match tryGreedy R (n - 2) with
    | some ls =>
      ls.all (fun x => decide (0 < x)) &&
      decide ((ls.map (· + 1)).sum + 2 ≤ n) &&
      decide ((ls.map (fun x => x * x - 1)).sum = R)
    | none =>
      match findNestedAux (min (n - 2) (isqrt55 (R + 1))) R 0 with
      | some (L, ls) =>
        ls.all (fun x => decide (0 < x)) &&
        decide (L + 2 ≤ n) &&
        decide ((ls.map (· + 1)).sum + 2 ≤ L) &&
        decide ((L * L - 1) + (ls.map (fun x => x * x - 1)).sum = R)
      | none =>
        let p := smallPerm n
        decide (p.Perm (List.range' 1 n)) &&
        decide (p.getLast? = some n) &&
        decide (p.head?.getD 0 < (p[n - 2]?).getD 0) &&
        decide (cyclicProductSum p % n ^ 2 = 0)

private theorem checkSmall_all : ∀ j : Fin 62, checkSmall j.val = true := by decide +kernel

private theorem small_solution (n : ℕ) (hn : 5 < n) (hlt : n < 62) : 0 < a n := by
  have h := checkSmall_all ⟨n, hlt⟩
  simp only [checkSmall, show ¬ n ≤ 5 by omega, ↓reduceIte] at h
  generalize hR : ((n % 3) * n ^ 2 + 2 * n) / 3 = R at h
  cases h1 : tryGreedy R (n - 2) with
  | some ls =>
    rw [h1] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact plan_solution n hn ls h.1.1 h.1.2 (hR ▸ h.2)
  | none =>
    rw [h1] at h
    cases h2 : findNestedAux (min (n - 2) (isqrt55 (R + 1))) R 0 with
    | some p =>
      rcases p with ⟨L, ls⟩
      rw [h2] at h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact nested_plan_solution n L hn ls h.1.1.1 h.1.1.2 h.1.2 (hR ▸ h.2)
    | none =>
      rw [h2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact board_positive n (smallPerm n) h.1.1.1 h.1.1.2 h.1.2 h.2

private theorem solution : type_of% @OMA.S_oeis_a346391.main := fun n hn =>
  if h : n < 62 then small_solution n hn h else large_solution n (by omega)

end OMA.P_oeis_a346391

theorem OMA.solution : type_of% @OMA.S_oeis_a346391.main :=
  OMA.P_oeis_a346391.solution
