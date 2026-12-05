import OMAStatements.S_oeis_a002063

theorem OMA.solution : type_of% @OMA.S_oeis_a002063.main := by
  refine fun x => ⟨?_, fun ⟨n, h⟩ => ⟨2*n, 2*n+3, by omega, by rw [h, pow_add, pow_mul]; ring⟩⟩
  rintro ⟨i, j, hij, h⟩
  induction i using Nat.strongRecOn generalizing x j with
  | _ i ih =>
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' x <;>
    obtain _ | _ | i := i <;> obtain _ | _ | j := j <;> ring_nf at h <;> try omega
  · obtain ⟨n, hn⟩ := ih i (by omega) r j (by omega) (by omega)
    exact ⟨n+1, by ring_nf; omega⟩
  · have hr : r * (r+1) = 2^j := by ring_nf; omega
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hr)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hr)
    rcases b with _ | b
    exact ⟨0, rfl⟩
    rcases a with _ | a; simp at ha; omega
