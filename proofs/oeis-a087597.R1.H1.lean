import OMAReductions.R_oeis_a087597_R1

/-!
# Quadratic growth under simultaneous decimal block insertion

A word is read from its least significant digit toward its most significant digit.
At each digit, the reader may emit either that digit or a function of it and its
neighbor. A repeated block returns to the same boundary digit, so each copy
contributes the same value at a successive power of the block base. With two
insertion sites of equal width, the resulting value is quadratic in the geometric sum.
-/

namespace A087597BlockWords

private def readEdges (g : Fin 10 → Fin 10 → ℕ) (after : Fin 10) : List (Fin 10) → ℕ
  | [] => 0
  | x :: xs => g x (xs.headD after) + 10 * readEdges g after xs

private theorem head_append (u v : List (Fin 10)) (d : Fin 10) :
    (u ++ v).headD d = u.headD (v.headD d) := by
  cases u <;> rfl

private theorem read_append (g : Fin 10 → Fin 10 → ℕ) (d : Fin 10) (u v : List (Fin 10)) :
    readEdges g d (u ++ v) = readEdges g (v.headD d) u + 10 ^ u.length * readEdges g d v := by
  induction u with
  | nil => simp [readEdges]
  | cons x xs ih =>
    simp only [List.cons_append, readEdges, List.length_cons, pow_succ, head_append, ih]
    ring

private theorem copies_head (a d : Fin 10) (u rest : List (Fin 10)) (k : ℕ) :
    ((List.replicate k (a :: u)).flatten ++ (a :: rest)).headD d = a := by
  cases k with
  | zero => rfl
  | succ k => simp [List.replicate_succ]

private theorem geom_next (q k : ℕ) :
    (∑ r ∈ Finset.range (k+1), q^r) = 1 + q * (∑ r ∈ Finset.range k, q^r) := by
  rw [Finset.sum_range_succ']
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]
  simp [Nat.add_comm]

private theorem geom_factor (q k : ℕ) (hq : 0 < q) :
    q^k = 1 + (q-1) * (∑ r ∈ Finset.range k, q^r) := by
  cases q with
  | zero => omega
  | succ p =>
    simp only [Nat.succ_sub_one]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, geom_next, ih]
      ring

private theorem read_copies (g : Fin 10 → Fin 10 → ℕ) (d a : Fin 10)
    (u rest : List (Fin 10)) (k : ℕ) :
    let q : ℕ := 10 ^ (u.length + 1)
    readEdges g d ((List.replicate k (a :: u)).flatten ++ a :: rest) =
      readEdges g a (a :: u) * (∑ r ∈ Finset.range k, q^r) +
      q^k * readEdges g d (a :: rest) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, read_append,
      copies_head, ih, List.length_cons, geom_next, pow_succ]
    ring

private theorem reading_quadratic (lo u mid v hi : List (Fin 10)) (a b top : Fin 10)
    (hw : u.length = v.length) (g : Fin 10 → Fin 10 → ℕ) :
    let q : ℕ := 10 ^ (u.length + 1)
    let s := fun k : ℕ => ∑ r ∈ Finset.range k, q^r
    ∃ A B C : ℕ, ∀ k : ℕ,
      readEdges g top (lo ++ ((List.replicate k (a :: u)).flatten ++ ((a :: mid) ++
        ((List.replicate k (b :: v)).flatten ++ (b :: hi))))) =
        A * s k ^ 2 + B * s k + C := by
  let q : ℕ := 10 ^ (u.length + 1)
  let d := q - 1
  let p : ℕ := 10 ^ lo.length
  let r : ℕ := 10 ^ (mid.length + 1)
  let L := readEdges g a lo
  let U := readEdges g a (a :: u)
  let M := readEdges g b (a :: mid)
  let V := readEdges g b (b :: v)
  let H := readEdges g top (b :: hi)
  refine ⟨p*d*r*(V+d*H), p*(U+d*(M+r*H)+r*(V+d*H)), L+p*(M+r*H), ?_⟩
  intro k
  let s := ∑ i ∈ Finset.range k, q^i
  have hq : 0 < q := by dsimp [q]; positivity
  have hf : q ^ k = 1 + d*s := geom_factor q k hq
  let tailV := (List.replicate k (b :: v)).flatten ++ (b :: hi)
  have hv : tailV.headD top = b := copies_head b top v _ k
  have ev : readEdges g top tailV = V*s + q^k*H := by
    dsimp only [tailV, V, s, q, H]
    rw [hw]
    exact read_copies g top b v _ k
  let tailU := (List.replicate k (a :: u)).flatten ++ ((a :: mid) ++ tailV)
  have hu : tailU.headD top = a := copies_head a top u _ k
  have em : readEdges g top ((a :: mid) ++ tailV) = M + r*(V*s+q^k*H) := by
    rw [read_append, hv, ev]
    rfl
  have eu : readEdges g top tailU = U*s + q^k*(M+r*(V*s+q^k*H)) := by
    change readEdges g top ((List.replicate k (a :: u)).flatten ++ a :: (mid ++ tailV)) = _
    rw [read_copies]
    change U*s + q^k*readEdges g top ((a :: mid) ++ tailV) = _
    rw [em]
  change readEdges g top (lo ++ tailU) =
    p*d*r*(V+d*H)*s^2 + p*(U+d*(M+r*H)+r*(V+d*H))*s + (L+p*(M+r*H))
  rw [read_append, hu, eu, hf]
  change L+p*(U*s+(1+d*s)*(M+r*(V*s+(1+d*s)*H))) = _
  ring

private def edgeDifference (x y : Fin 10) := Int.natAbs ((x.val : ℤ) - y.val)

private def differences (xs : List (Fin 10)) : ℕ :=
  let ds := xs.map Fin.val
  Nat.ofDigits 10 (List.zipWith (fun a b => Int.natAbs ((a : ℤ) - b)) ds ds.tail)

private theorem read_digits (xs : List (Fin 10)) (top : Fin 10) :
    readEdges (fun x _ => x.val) top xs = Nat.ofDigits 10 (xs.map Fin.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readEdges, Nat.ofDigits_cons, ih]

private theorem read_differences (xs : List (Fin 10)) (top : Fin 10) :
    readEdges edgeDifference top (xs ++ [top]) = differences (xs ++ [top]) := by
  induction xs with
  | nil =>
    change Int.natAbs ((top.val : ℤ) - top.val) + 10 * 0 = 0
    simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      change edgeDifference x top + 10 * readEdges edgeDifference top [top] = _
      rw [show readEdges edgeDifference top [top] = differences [top] from ih]
      rfl
    | cons y ys =>
      change edgeDifference x y + 10 * readEdges edgeDifference top ((y :: ys) ++ [top]) = _
      rw [ih]
      rfl

private theorem decimal_digits (xs : List (Fin 10)) (top : Fin 10) (hp : 0 < top.val) :
    Nat.digits 10 (Nat.ofDigits 10 ((xs ++ [top]).map Fin.val)) = (xs ++ [top]).map Fin.val := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    exact a.isLt
  · intro hn
    simpa using (Nat.ne_of_gt hp)

private theorem block_law : OMA.R_oeis_a087597_R1.H1 := by
  intro lo u mid v hi a b htop hw
  dsimp only
  intro f hf
  let upper := b :: hi
  have hu : upper ≠ [] := List.cons_ne_nil _ _
  let t := upper.getLast hu
  let pref := fun k : ℕ => lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
      (List.replicate k (b :: v)).flatten
  let num := fun k : ℕ => Nat.ofDigits 10 (((pref k) ++ upper).map Fin.val)
  have word (k : ℕ) : (pref k ++ upper.dropLast) ++ [t] = pref k ++ upper := by
    rw [List.append_assoc, List.dropLast_append_getLast hu]
  rcases hf with rfl | rfl
  · obtain ⟨A, B, C, h⟩ := reading_quadratic lo u mid v hi a b t hw (fun x _ => x.val)
    refine ⟨A, B, C, fun k => ?_⟩
    change num k = _
    have hv : num k = readEdges (fun x _ => x.val) t (pref k ++ upper) := (read_digits _ _).symm
    rw [hv]
    simpa [pref, upper, List.append_assoc] using h k
  · obtain ⟨A, B, C, h⟩ := reading_quadratic lo u mid v hi a b t hw edgeDifference
    refine ⟨A, B, C, fun k => ?_⟩
    change OMA.S_oeis_a087597.a040115 (num k) = _
    have hv : OMA.S_oeis_a087597.a040115 (num k) = readEdges edgeDifference t (pref k ++ upper) := by
      change OMA.S_oeis_a087597.a040115 (Nat.ofDigits 10 ((pref k ++ upper).map Fin.val)) = _
      rw [← word k, read_differences]
      unfold OMA.S_oeis_a087597.a040115
      rw [decimal_digits (pref k ++ upper.dropLast) t htop]
      rfl
    rw [hv]
    simpa [pref, upper, List.append_assoc] using h k

end A087597BlockWords

theorem OMA.solution : OMA.R_oeis_a087597_R1.H1 := by
  exact A087597BlockWords.block_law
