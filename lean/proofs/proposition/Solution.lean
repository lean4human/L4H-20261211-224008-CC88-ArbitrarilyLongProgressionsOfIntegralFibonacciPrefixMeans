import Target

open Matrix Finset

private def fibMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 0]

private theorem fibMatrix_pow_succ (R : Type*) [Semiring R] (k : ℕ) :
    fibMatrix R ^ (k + 1) =
      !![(Nat.fib (k + 2) : R), Nat.fib (k + 1); Nat.fib (k + 1), Nat.fib k] := by
  induction k with
  | zero => simp [fibMatrix]
  | succ k ih =>
    rw [pow_succ (fibMatrix R) (k + 1), ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMatrix, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ac_rfl

private theorem fibMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    f.mapMatrix (fibMatrix R) = fibMatrix S := by
  change (fibMatrix R).map f = fibMatrix S
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibMatrix, Matrix.map_apply]

private theorem fibMatrix_pow_mul {R : Type*} [Semiring R] {k n : ℕ}
    (h : fibMatrix R ^ k = 1) (hd : k ∣ n) : fibMatrix R ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul, h, one_pow]

private def localFactor (p : ℕ) : ℕ := (p ^ 2 - 1) * (p - 1)

-- The order of the matrix divides the size of the finite general linear group.
private theorem prime_period {p : ℕ} (hp : p.Prime) :
    fibMatrix (ZMod p) ^ (p * localFactor p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdet : IsUnit (fibMatrix (ZMod p)).det := by
    simp [fibMatrix, Matrix.det_fin_two]
  let M := Matrix.GeneralLinearGroup.mk'' (fibMatrix (ZMod p)) hdet
  have hcard : Nat.card (GL (Fin 2) (ZMod p)) = p * localFactor p := by
    rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    unfold localFactor
    have h : p ^ 2 - p = p * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, pow_two, mul_one]
    rw [h]
    ac_rfl
  have h : M ^ (p * localFactor p) = 1 := by rw [← hcard, pow_card_eq_one']
  exact congrArg (fun U : GL (Fin 2) (ZMod p) => (U : Matrix (Fin 2) (Fin 2) (ZMod p))) h

private theorem intEntryDvd {m : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (Int.castRingHom (ZMod m)).mapMatrix A = 0) (i j : Fin 2) :
    (m : ℤ) ∣ A i j :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M i j) h)

private theorem matrix_eq_zero_of_entry_dvd {m : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ i j, (m : ℤ) ∣ A i j) : (Int.castRingHom (ZMod m)).mapMatrix A = 0 := by
  ext i j
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)

private theorem lift_period {p a k : ℕ} (ha : 0 < a)
    (h : fibMatrix (ZMod (p ^ a)) ^ k = 1) :
    fibMatrix (ZMod (p ^ (a + 1))) ^ (k * p) = 1 := by
  let X := fibMatrix ℤ ^ k
  let S := ∑ i ∈ range p, X ^ i
  let reduction (m : ℕ) := (Int.castRingHom (ZMod m)).mapMatrix (m := Fin 2)
  have hX : ∀ m, reduction m X = fibMatrix (ZMod m) ^ k := by
    intro m
    rw [show X = fibMatrix ℤ ^ k from rfl, map_pow, fibMatrix_map]
  have hdiff : reduction (p ^ a) (X - 1) = 0 := by rw [map_sub, map_one, hX, h, sub_self]
  have hlow : reduction p X = 1 := by
    have hd : p ∣ p ^ a := dvd_pow_self _ (by omega)
    have he := congrArg ((ZMod.castHom hd (ZMod p)).mapMatrix (m := Fin 2)) h
    rw [hX]
    simpa only [map_pow, fibMatrix_map, map_one] using he
  have hS : reduction p S = 0 := by
    simp [S, map_sum, map_pow, hlow]
  -- The two factors vanish modulo p and p^a, respectively.
  have hprod : reduction (p ^ (a + 1)) (S * (X - 1)) = 0 := by
    apply matrix_eq_zero_of_entry_dvd
    intro i j
    rw [Matrix.mul_apply, pow_succ, Nat.cast_mul, Nat.cast_pow]
    apply Finset.dvd_sum
    intro z _
    simpa only [Nat.cast_pow, mul_comm (p : ℤ)] using
      mul_dvd_mul (intEntryDvd hS i z) (intEntryDvd hdiff z j)
  rw [show S * (X - 1) = X ^ p - 1 from geom_sum_mul X p, map_sub, map_pow, map_one, hX,
    sub_eq_zero, ← pow_mul] at hprod
  exact hprod

private theorem prime_pow_period {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) :
    fibMatrix (ZMod (p ^ a)) ^ (p ^ a * localFactor p) = 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | hn
    · change fibMatrix (ZMod (p ^ 1)) ^ (p ^ 1 * localFactor p) = 1
      rw [pow_one]
      exact prime_period hp
    · have h := lift_period (Nat.pos_of_ne_zero hn) (ih (Nat.pos_of_ne_zero hn))
      simpa only [pow_succ, mul_right_comm] using h

private theorem localFactor_dvd {p B : ℕ} (hp : p.Prime) (hpB : p ≤ B) (hB : 3 ≤ B) :
    localFactor p ∣ B.factorial ^ 4 := by
  have hsub : p - 1 ∣ B.factorial :=
    Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  have hadd : p + 1 ∣ B.factorial ^ 2 := by
    by_cases ht : p = 2
    · subst p
      exact (Nat.dvd_factorial (by decide : 0 < 3) hB).trans (dvd_pow_self _ (by decide))
    · obtain ⟨u, hu⟩ := hp.odd_of_ne_two ht
      have he : p + 1 = 2 * (u + 1) := by omega
      rw [he, pow_two]
      exact mul_dvd_mul (Nat.dvd_factorial (by decide) (by omega))
        (Nat.dvd_factorial (by omega) (by omega))
  have hf : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [Nat.sub_mul]
    have h : p * (p + 1) = p ^ 2 + p := by ring
    rw [h, one_mul]
    omega
  rw [localFactor, hf]
  convert mul_dvd_mul (mul_dvd_mul hsub hadd) hsub using 1
  ring

private theorem prime_coprime_factor {p : ℕ} (hp : p.Prime) :
    p.Coprime (localFactor p) := by
  have hf : ¬ p ∣ p ^ 2 - 1 := by
    intro h
    have hd : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
    have hone : p ∣ 1 := by
      convert Nat.dvd_sub hd h using 1
      have hp2 : 1 ≤ p ^ 2 := by
        have := hp.two_le
        nlinarith
      omega
    exact hp.ne_one (Nat.dvd_one.mp hone)
  apply hp.coprime_iff_not_dvd.mpr
  rw [localFactor, hp.dvd_mul]
  exact not_or.mpr ⟨hf, fun h => by
    have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) h
    have := hp.two_le
    omega⟩

private theorem sum_cast_eq_fib (R : Type*) [Ring R] (n : ℕ) :
    (↑(∑ i ∈ Icc 1 n, Nat.fib i) : R) = (Nat.fib (n + 2) : R) - 1 := by
  have hset : Icc 1 n = Ico 1 (n + 1) := by
    ext i
    simp
  rw [hset, Nat.cast_sum, Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1)]
  simp only [range_one, sum_singleton, Nat.fib_zero, Nat.cast_zero, sub_zero]
  rw [Nat.fib_succ_eq_succ_sum (n + 1), Nat.cast_add, Nat.cast_sum, Nat.cast_one, add_sub_cancel_right]

theorem wishpool_solution : wishpool_target_prop := by
  intro length _
  -- The factorial contains all small prime factors needed by the periods.
  let B := max length 3
  let N := B.factorial ^ 4
  have hB : 3 ≤ B := le_max_right _ _
  have hN : 2 ≤ N := by
    have h := Nat.factorial_le hB
    change 6 ≤ B.factorial at h
    exact (by decide : 2 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left h 4)
  refine ⟨N, N, hN, by omega, ?_⟩
  intro offset hoffset
  let n := N + offset * N
  have hn_mul : n = (offset + 1) * N := by dsimp [n]; ring
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p a hp ha
  by_cases haz : a = 0
  · simp [haz]
  have hpd : p ∣ n := (dvd_pow_self p (Nat.pos_of_ne_zero haz).ne').trans ha
  have hpB : p ≤ B := by
    rw [hn_mul, hp.dvd_mul] at hpd
    rcases hpd with hd | hd
    · exact (Nat.le_of_dvd (by omega) hd).trans
        ((show offset + 1 ≤ length by omega).trans (le_max_left _ _))
    · exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  have hfactor : localFactor p ∣ n :=
    (localFactor_dvd hp hpB hB).trans (by rw [hn_mul]; exact dvd_mul_left _ _)
  have hexponent : p ^ a * localFactor p ∣ n :=
    ((prime_coprime_factor hp).pow_left a).mul_dvd_of_dvd_of_dvd ha hfactor
  have hperiod := fibMatrix_pow_mul (prime_pow_period hp a (Nat.pos_of_ne_zero haz)) hexponent
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sum_cast_eq_fib, sub_eq_zero]
  rw [← show (fibMatrix (ZMod (p ^ a)) ^ (n + 2)) 0 1 = (Nat.fib (n + 2) : ZMod (p ^ a)) by
    rw [show n + 2 = (n + 1) + 1 by omega, fibMatrix_pow_succ]
    rfl, pow_add, hperiod, one_mul]
  simp [fibMatrix_pow_succ (ZMod (p ^ a)) 1]
