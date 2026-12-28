module

public import W1Infinity.Yangian.Shifted.Raising
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The algebra of M2 branes with arbitrary parameters

The generators `t n m` satisfy the commutator relations in `M2Relations`. The parameters `σ₂` and `σ₃` are arbitrary
elements of a commutative `ℚ`-algebra. We use the convention of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §2, at
matrix rank one. The algebra is a deformed double current algebra of `gl₁`. Such algebras were introduced by N. Guay.

A family in any associative algebra satisfying the relations determines a homomorphism from `M2 σ₂ σ₃`
by `M2.lift`. It suffices to specify the values on `t 0 m` and `t 2 0`, since repeated commutation with
`t 2 0` recovers the entire family (`M2.hom_ext_generators`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace M2

/-- The generator with indices `n,m` before imposing the relations. -/
def free (R : Type*) [CommRing R] (n m : ℕ) : FreeAlgebra R (ℕ × ℕ) := FreeAlgebra.ι R (n, m)

/-- The low commutators and the cubic relation on the free algebra. -/
inductive Rel (σ₂ σ₃ : R) : FreeAlgebra R (ℕ × ℕ) → FreeAlgebra R (ℕ × ℕ) → Prop
  | low (p q : ℕ) (hpq : p + q ≤ 2) (n m : ℕ) :
      Rel σ₂ σ₃ ⁅free R p q, free R n m⁆ (((m : R) * p - (n : R) * q) • free R (p + n - 1) (q + m - 1))
  | cubic (d : ℕ) :
      Rel σ₂ σ₃ ⁅free R 3 0, free R 0 (d + 3)⁆ ((3 * ((d : R) + 3)) • free R 2 (d + 2) +
        (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • free R 0 d +
          (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ Finset.range (d + 1),
            (((m : R) + 1) * ((d : R) + 1 - m)) • (free R 0 m * free R 0 (d - m))))

/-- The quotient relations impose exactly `M2Relations` on the images of the generators. -/
theorem relations_iff {A : Type*} [Ring A] [Algebra R A] {σ₂ σ₃ : R} (φ : FreeAlgebra R (ℕ × ℕ) →ₐ[R] A) :
    M2Relations σ₂ σ₃ (fun n m => φ (free R n m)) ↔ ∀ ⦃x y⦄, Rel σ₂ σ₃ x y → φ x = φ y := by
  constructor
  · intro h x y hxy
    cases hxy with
    | low p q hpq n m => simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using h.low p q hpq n m
    | cubic d =>
      simpa only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, map_sum] using h.cubic d
  · intro h
    constructor
    · intro p q hpq n m
      simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using h (.low p q hpq n m)
    · intro d
      simpa only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, map_sum] using h (.cubic d)

end M2

/-- The algebra of M2 branes over `R`, presented by the relations at `σ₂, σ₃`. -/
def M2 (σ₂ σ₃ : R) : Type _ := RingQuot (M2.Rel σ₂ σ₃)
deriving Inhabited, Ring, Algebra R

namespace M2

variable (σ₂ σ₃ : R)

/-- The quotient map. -/
def mkAlgHom : FreeAlgebra R (ℕ × ℕ) →ₐ[R] M2 σ₂ σ₃ := RingQuot.mkAlgHom R (Rel σ₂ σ₃)

/-- The mode `t_{n,m}`. -/
def t (n m : ℕ) : M2 σ₂ σ₃ := mkAlgHom σ₂ σ₃ (free R n m)

/-- The canonical family satisfies the defining relations. -/
theorem relations : M2Relations σ₂ σ₃ (t σ₂ σ₃) :=
  (relations_iff (mkAlgHom σ₂ σ₃)).mpr fun _ _ h => RingQuot.mkAlgHom_rel R h

variable {σ₂ σ₃} {A : Type*} [Ring A] [Algebra R A] {u : ℕ → ℕ → A}

/-- The homomorphism defined by a solution of the relations. -/
def lift (h : M2Relations σ₂ σ₃ u) : M2 σ₂ σ₃ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Function.uncurry u), (relations_iff _).mp <| by
    simpa only [free, FreeAlgebra.lift_ι_apply, Function.uncurry] using h⟩

/-- Evaluation of a lift on a generator. -/
@[simp] theorem lift_t (h : M2Relations σ₂ σ₃ u) (n m : ℕ) : lift h (t σ₂ σ₃ n m) = u n m := by
  have e (x : FreeAlgebra R (ℕ × ℕ)) :
      lift h (mkAlgHom σ₂ σ₃ x) = FreeAlgebra.lift R (Function.uncurry u) x :=
    RingQuot.liftAlgHom_mkAlgHom_apply R _ _ x
  rw [t, e, free, FreeAlgebra.lift_ι_apply]
  rfl

/-- Two homomorphisms agreeing on all modes coincide. -/
@[ext] theorem hom_ext {B : Type*} [Semiring B] [Algebra R B] {φ ψ : M2 σ₂ σ₃ →ₐ[R] B}
    (h : ∀ n m, φ (t σ₂ σ₃ n m) = ψ (t σ₂ σ₃ n m)) : φ = ψ :=
  RingQuot.ringQuot_ext' R φ ψ (FreeAlgebra.hom_ext (funext fun g => h g.1 g.2))

/-- The low relation for `t₂,₀` gives a recursion in `n`: `t_{n+1,m} = [t₂,₀, t_{n,m+1}] / (2(m+1))`. -/
theorem t_succ (n m : ℕ) : t σ₂ σ₃ (n + 1) m =
    ratInv R (2 * (m + 1)) • ⁅t σ₂ σ₃ 2 0, t σ₂ σ₃ n (m + 1)⁆ := by
  have h : ⁅t σ₂ σ₃ 2 0, t σ₂ σ₃ n (m + 1)⁆ = (2 * ((m : R) + 1)) • t σ₂ σ₃ (n + 1) m := by
    simpa [show 2 + n - 1 = n + 1 by omega, mul_comm] using (relations σ₂ σ₃).low 2 0 (by decide) n (m + 1)
  rw [h, smul_smul, mul_comm, two_mul_ratInv, one_smul]

/-- The vertical axis and `t₂,₀` generate the algebra. -/
theorem adjoin_eq_top (σ₂ σ₃ : R) :
    Algebra.adjoin R (insert (t σ₂ σ₃ 2 0) (Set.range (t σ₂ σ₃ 0))) = ⊤ := by
  let S := Algebra.adjoin R (insert (t σ₂ σ₃ 2 0) (Set.range (t σ₂ σ₃ 0)))
  have h₂ : t σ₂ σ₃ 2 0 ∈ S := Algebra.subset_adjoin (.inl rfl)
  have h (n m : ℕ) : t σ₂ σ₃ n m ∈ S := by
    induction n generalizing m with
    | zero => exact Algebra.subset_adjoin (.inr ⟨m, rfl⟩)
    | succ n ih =>
      rw [t_succ, Ring.lie_def]
      exact S.smul_mem (S.sub_mem (S.mul_mem h₂ (ih _)) (S.mul_mem (ih _) h₂)) _
  refine Algebra.eq_top_iff.mpr fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel σ₂ σ₃) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem _
  | grade1 g => exact h g.1 g.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The images of the vertical axis and `t₂,₀` determine a homomorphism. -/
theorem hom_ext_generators {B : Type*} [Semiring B] [Algebra R B] {φ ψ : M2 σ₂ σ₃ →ₐ[R] B}
    (h₀ : ∀ m, φ (t σ₂ σ₃ 0 m) = ψ (t σ₂ σ₃ 0 m)) (h₂ : φ (t σ₂ σ₃ 2 0) = ψ (t σ₂ σ₃ 2 0)) : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top σ₂ σ₃)
  rintro x (rfl | ⟨m, rfl⟩)
  · exact h₂
  · exact h₀ m

end M2

end W1Infinity.Yangian.Shifted
