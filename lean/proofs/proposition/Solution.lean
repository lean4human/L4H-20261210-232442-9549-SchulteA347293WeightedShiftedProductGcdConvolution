import Target

open scoped BigOperators

theorem SchulteGcd.mobius_expand (R : Type) [CommRing R] (f : ℕ → R) {n : ℕ}
    (hn : 0 < n) :
    (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : R) * f (d / e)) =
      f n := by
  let g (d : ℕ) : R :=
    ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : R) * f (d / e)
  change ∑ d ∈ n.divisors, g d = f n
  apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr _ n hn
  intro d hd
  dsimp [g]
  exact Nat.sum_divisorsAntidiagonal (fun e b => (ArithmeticFunction.moebius e : R) * f b)

theorem SchulteGcd.count_modular_pairs (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, ∑ y : ZMod q, if x * y = -1 then 1 else 0 : ℕ) = q.totient := by
  classical
  let S := {xy : ZMod q × ZMod q // xy.1 * xy.2 = -1}
  have e : (ZMod q)ˣ ≃ S := Equiv.ofBijective
    (fun u => ⟨(↑u, -(↑u⁻¹ : ZMod q)), by simp⟩) (by
      constructor
      · intro u v huv
        exact Units.ext (congrArg (fun z : S => z.val.1) huv)
      · rintro ⟨⟨x, y⟩, hxy⟩
        let u : (ZMod q)ˣ :=
          ⟨x, -y, by rw [mul_neg, hxy, neg_neg],
            by rw [mul_comm, mul_neg, hxy, neg_neg]⟩
        exact ⟨u, Subtype.ext (Prod.ext rfl (neg_neg y))⟩)
  rw [← Fintype.sum_prod_type']
  have hs : (∑ xy : ZMod q × ZMod q, if xy.1 * xy.2 = -1 then 1 else 0 : ℕ)
      = Fintype.card S := by
    simp [S, Fintype.card_subtype]
  rw [hs, ← Fintype.card_congr e, ZMod.card_units_eq_totient]

theorem SchulteGcd.count_lifts (q k : ℕ) [NeZero q] :
    (∑ x : Fin (k * q), ∑ y : Fin (k * q),
      if q ∣ 1 + x.val * y.val then 1 else 0 : ℕ) = k ^ 2 * q.totient := by
  classical
  let e : Fin k × Fin q ≃ Fin (k * q) := finProdFinEquiv
  let g (x y : ZMod q) : ℕ := if x * y = -1 then 1 else 0
  let z := (ZMod.finEquiv q).toEquiv
  have hz (a : Fin q) : z a = (a.val : ZMod q) := by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast_of_lt a.isLt]
    cases q with
    | zero => exact Fin.elim0 a
    | succ r => rfl
  have hcast (a : Fin k × Fin q) : ((e a).val : ZMod q) = z a.2 := by
    rw [hz]
    change (↑(a.2.val + q * a.1.val) : ZMod q) = _
    simp
  let indicator (x y : Fin (k * q)) : ℕ := if q ∣ 1 + x.val * y.val then 1 else 0
  have he (a b : Fin k × Fin q) : indicator (e a) (e b) = g (z a.2) (z b.2) := by
    have h : q ∣ 1 + (e a).val * (e b).val ↔ z a.2 * z b.2 = -1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hcast, hcast, add_comm (1 : ZMod q), ← eq_neg_iff_add_eq_zero]
    simp [indicator, g, h]
  have hsum (f : ZMod q → ℕ) :
      (∑ a : Fin k × Fin q, f (z a.2)) = k * ∑ x : ZMod q, f x := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : Fin k, ∑ a : Fin q, f (z a)) = _
    rw [z.sum_comp f]
    simp
  change (∑ x, ∑ y, indicator x y) = _
  calc
    (∑ x, ∑ y, indicator x y) =
        ∑ a, ∑ y, indicator (e a) y := (e.sum_comp _).symm
    _ = ∑ a, ∑ b, indicator (e a) (e b) :=
      Finset.sum_congr rfl fun a _ => (e.sum_comp _).symm
    _ = ∑ a : Fin k × Fin q, ∑ b : Fin k × Fin q, g (z a.2) (z b.2) := by simp only [he]
    _ = k ^ 2 * q.totient := by
      have hrow (a : Fin k × Fin q) :
          (∑ b : Fin k × Fin q, g (z a.2) (z b.2)) = k * ∑ y : ZMod q, g (z a.2) y :=
        hsum (g (z a.2))
      simp_rw [hrow]
      rw [← Finset.mul_sum, hsum (fun x => ∑ y : ZMod q, g x y)]
      rw [show (∑ x : ZMod q, ∑ y : ZMod q, g x y) = q.totient from count_modular_pairs q]
      ring

theorem SchulteGcd.count_divisible {q n : ℕ} (hn : 0 < n) (hqn : q ∣ n)
    (R : Type) [CommRing R] :
    (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n,
      if q ∣ 1 + x * y then (1 : R) else 0) = ((n / q : ℕ) : R) ^ 2 * (q.totient : R) := by
  have : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hqn hn).ne'⟩
  have h := count_lifts q (n / q)
  rw [Nat.div_mul_cancel hqn] at h
  have hr : (∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n,
      if q ∣ 1 + x * y then (1 : ℕ) else 0) = (n / q) ^ 2 * q.totient := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun x => ∑ y ∈ Finset.range n, if q ∣ 1 + x * y then (1 : ℕ) else 0)]
    convert h using 1
    exact Finset.sum_congr rfl fun x _ =>
      (Fin.sum_univ_eq_sum_range (fun y => if q ∣ 1 + x.val * y then (1 : ℕ) else 0) n).symm
  have hcast (x y : ℕ) : ((if q ∣ 1 + x * y then (1 : ℕ) else 0 : ℕ) : R) =
      (if q ∣ 1 + x * y then 1 else 0) := by split <;> simp
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hcast]
    using congrArg (fun a : ℕ => (a : R)) hr

theorem wishpool_solution : wishpool_target_prop := by
  intro R _ f n hn
  classical
  let g (d : ℕ) : R := ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : R) * f (d / e)
  have hexpand (x y : ℕ) :
      f (Nat.gcd (1 + x * y) n) =
        ∑ q ∈ n.divisors, if q ∣ 1 + x * y then g q else 0 := by
    rw [← Finset.sum_filter]
    have heq : n.divisors.filter (fun q => q ∣ 1 + x * y) = (Nat.gcd (1 + x * y) n).divisors := by
      ext q
      have hpos : 0 < Nat.gcd (1 + x * y) n := Nat.gcd_pos_of_pos_right _ hn
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', hpos.ne', and_comm]
    rw [heq]
    exact (SchulteGcd.mobius_expand R f (Nat.gcd_pos_of_pos_right _ hn)).symm
  simp_rw [hexpand]
  calc
    _ = ∑ q ∈ n.divisors, ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n,
        if q ∣ 1 + x * y then g q else 0 := by
      simp_rw [Finset.sum_comm (s := Finset.range n) (t := n.divisors)]
    _ = ∑ q ∈ n.divisors, ((n / q : ℕ) : R) ^ 2 * (q.totient : R) * g q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hi (x y : ℕ) : (if q ∣ 1 + x * y then g q else 0) =
          (if q ∣ 1 + x * y then (1 : R) else 0) * g q := by split <;> simp
      simp_rw [hi, ← Finset.sum_mul]
      rw [SchulteGcd.count_divisible hn (Nat.mem_divisors.mp hq).1 R]
    _ = _ := by
      rw [← Nat.sum_div_divisors]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn := (Nat.mem_divisors.mp hd).1
      rw [Nat.div_div_self hdn hn.ne']
