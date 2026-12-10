import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (R : Type) [CommRing R] (f : ℕ → R) (n : ℕ), 0 < n →
    Finset.sum (Finset.range n) (fun x =>
      Finset.sum (Finset.range n) (fun y => f (Nat.gcd (1 + x * y) n))) =
    Finset.sum n.divisors (fun d =>
      (d : R) ^ 2 * (Nat.totient (n / d) : R) *
        Finset.sum (n / d).divisors (fun e =>
          (ArithmeticFunction.moebius e : R) * f ((n / d) / e)))
