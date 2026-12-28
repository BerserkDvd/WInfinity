module

public import W1Infinity.Yangian.Shifted.Presentation

/-!
# Change of coefficients for the algebra of M2 branes

The defining relations of `M2` are polynomial in the two parameters with rational coefficients.
We obtain a map for every change of parameters, independently of any representation.
The identity and composition laws hold on the presented algebra itself.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  (g : R →+* S) {σ₂ σ₃ : R} {τ₂ τ₃ : S} (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃)

include h₂ h₃ in
/-- The low and cubic commutators persist on restricting the scalar action along `g`. -/
theorem M2Relations.restrict {A : Type*} [Ring A] [Algebra R A] [Algebra S A]
    (hs : ∀ (r : R) (x : A), r • x = g r • x) {u : ℕ → ℕ → A}
    (h : M2Relations τ₂ τ₃ u) : M2Relations σ₂ σ₃ u where
  low p q hpq n m := by
    simpa only [hs, map_sub, map_mul, map_natCast] using h.low p q hpq n m
  cubic d := by
    simpa only [hs, map_ofNat, map_natCast, map_one, map_add, map_sub, map_neg, map_mul,
      map_ratAlgebraMap, h₂, h₃] using h.cubic d

namespace M2

/-- Induction on M2 elements using scalars, modes, addition and multiplication. -/
@[elab_as_elim] theorem induction {P : M2 σ₂ σ₃ → Prop} (scalar : ∀ r, P (algebraMap R _ r))
    (mode : ∀ n m, P (t σ₂ σ₃ n m)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) (x : M2 σ₂ σ₃) : P x := by
  have hx : x ∈ Algebra.adjoin R (insert (t σ₂ σ₃ 2 0) (Set.range (t σ₂ σ₃ 0))) := by
    rw [adjoin_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rcases hx with rfl | ⟨m, rfl⟩ <;> exact mode _ _
  | algebraMap r => exact scalar r
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- Change the coefficients and retain the indices of each mode. -/
def specialize (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃) : M2 σ₂ σ₃ →+* M2 τ₂ τ₃ :=
  letI : Algebra R (M2 τ₂ τ₃) := Algebra.compHom (M2 τ₂ τ₃) g
  have hs : ∀ (r : R) (x : M2 τ₂ τ₃), r • x = g r • x :=
    fun r x => (Algebra.smul_def r x).trans (Algebra.smul_def (g r) x).symm
  (lift (M2Relations.restrict g h₂ h₃ hs (relations τ₂ τ₃))).toRingHom

/-- Specialization on a generator. -/
@[simp] theorem specialize_t (n m : ℕ) : specialize g h₂ h₃ (t σ₂ σ₃ n m) = t τ₂ τ₃ n m := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_t]

/-- On central scalars the map is induced by `g`. -/
@[simp] theorem specialize_scalar (r : R) :
    specialize g h₂ h₃ (algebraMap R _ r) = algebraMap S _ (g r) := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl

/-- Specialization is semilinear over the coefficient map. -/
theorem specialize_smul (r : R) (x : M2 σ₂ σ₃) :
    specialize g h₂ h₃ (r • x) = g r • specialize g h₂ h₃ x := by
  rw [Algebra.smul_def, map_mul, specialize_scalar, Algebra.smul_def]

include h₂ h₃ in
/-- A surjective map of coefficients gives a surjective map of the presented algebras. -/
theorem specialize_surjective (hg : Function.Surjective g) :
    Function.Surjective (specialize g h₂ h₃) := by
  intro x
  induction x using induction with
  | scalar s =>
    obtain ⟨r, rfl⟩ := hg s
    exact ⟨_, specialize_scalar g h₂ h₃ r⟩
  | mode n m => exact ⟨_, specialize_t g h₂ h₃ n m⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

/-- The identity change of coefficients fixes every element. -/
@[simp] theorem specialize_id (x : M2 σ₂ σ₃) : specialize (RingHom.id R) rfl rfl x = x := by
  induction x using induction <;> simp_all only [specialize_scalar, RingHom.id_apply, specialize_t,
    map_add, map_mul]

/-- Two successive specializations agree with specialization along the composite. -/
theorem specialize_comp {U : Type*} [CommRing U] [Algebra ℚ U] (k : S →+* U)
    {υ₂ υ₃ : U} (k₂ : k τ₂ = υ₂) (k₃ : k τ₃ = υ₃) (x : M2 σ₂ σ₃) :
    specialize k k₂ k₃ (specialize g h₂ h₃ x) =
      specialize (k.comp g) ((congrArg k h₂).trans k₂) ((congrArg k h₃).trans k₃) x := by
  induction x using induction <;> simp_all only [specialize_scalar, RingHom.comp_apply, specialize_t,
    map_add, map_mul]

end M2
end W1Infinity.Yangian.Shifted
