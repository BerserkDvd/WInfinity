module

public import W1Infinity.VertexAlgebra.CurrentEnergy
public import W1Infinity.VertexAlgebra.Heisenberg

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Decoupling a free boson

Let `a` be a current of invertible level `κ` in a vertex algebra `V` whose zero mode vanishes and
whose positive modes are locally nilpotent. Then multiplication is an isomorphism of vertex
algebras (`decoupling`)

`H(κ) ⊗ Com(a) ≅ V`, `x ⊗ c ↦ x₍₋₁₎c`,

where `H(κ)` is the Heisenberg algebra of one boson and `Com(a)` the commutant of `a`. The proof
uses the operator `D = (aa)₍₁₎/(2κ)`, which counts the energy of the boson.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

/-! ### The multiplication map -/

section Multiplication

variable {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R)) (h0 : ∀ v, prod (𝕜 := R) 0 a v = 0)

/-- The image of the Heisenberg algebra commutes with the commutant of `a`. -/
theorem heisenbergHom_comm (x : MultiHeisenbergVOA R 1 (κ : R)) (c : (commutantOf R a).carrier)
    (n : ℕ) : prod (𝕜 := R) (n : ℤ) (heisenbergHom h x) ((commutantOf R a).valHom c) = 0 := by
  -- `heisenbergHom h x` lies in the commutant of `c`, because `a` does
  have hc : a ∈ (commutantOf R c.1).carrier := fun n => prod_nonneg_symm c.2 n
  have key : x ∈ (commutantOf R c.1).carrier.comap (heisenbergHom h).toLinearMap := by
    have hx : x ∈ allWords R (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) :=
      allWords_J (κ : R) ▸ Submodule.mem_top
    refine allWords_le (M := (commutantOf R c.1).carrier.comap (heisenbergHom h).toLinearMap)
      ?_ (fun i r y hy => ?_) hx
    · change heisenbergHom h (vac (𝕜 := R)) ∈ (commutantOf R c.1).carrier
      rw [VertexAlgHom.map_vac]; exact (commutantOf R c.1).vac_mem'
    · change heisenbergHom h (prod (𝕜 := R) _ _ y) ∈ (commutantOf R c.1).carrier
      rw [VertexAlgHom.map_prod, heisenbergHom_J]
      exact (commutantOf R c.1).prod_mem' _ hc hy
  exact prod_nonneg_symm key n

/-- Multiplication `H(κ) ⊗ Com(a) → V`. -/
def decouplingHom : VertexAlgHom R
    (MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier) V :=
  mulHom (heisenbergHom h) (commutantOf R a).valHom (heisenbergHom_comm h)

theorem decouplingHom_tmul (x : MultiHeisenbergVOA R 1 (κ : R)) (c : (commutantOf R a).carrier) :
    decouplingHom h (x ⊗ₜ c) = prod (𝕜 := R) (-1) (heisenbergHom h x) c.1 := rfl

theorem decouplingHom_vac_tmul (c : (commutantOf R a).carrier) :
    decouplingHom h (vac (𝕜 := R) ⊗ₜ c) = c.1 := by
  rw [decouplingHom_tmul, VertexAlgHom.map_vac, vac_neg_one]

/-- The current of the tensor product. -/
def leftCurrent (a : V) (κ : R) : MultiHeisenbergVOA R 1 κ ⊗[R] (commutantOf R a).carrier :=
  MultiHeisenbergVOA.J 0 ⊗ₜ vac (𝕜 := R)

theorem decouplingHom_leftCurrent : decouplingHom h (leftCurrent a (κ : R)) = a := by
  unfold leftCurrent
  rw [decouplingHom_tmul, heisenbergHom_J]
  exact prod_neg_one_vac a

theorem leftCurrent_isCurrent (a : V) (κ : R) : IsCurrent (R := R) (leftCurrent a κ) κ := by
  have hb := boson_current (L := 1) κ 0
  unfold leftCurrent
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [prod_left, hb.zero, TensorProduct.zero_tmul]
  · rw [prod_left, hb.one, ← TensorProduct.smul_tmul']; rfl
  · rw [prod_left, hb.ge_two k hk, TensorProduct.zero_tmul]

theorem leftCurrent_zero (a : V) (κ : R)
    (t : MultiHeisenbergVOA R 1 κ ⊗[R] (commutantOf R a).carrier) :
    prod (𝕜 := R) 0 (leftCurrent a κ) t = 0 := by
  unfold leftCurrent
  induction t using TensorProduct.inductionOn with
  | tmul x c =>
    rw [prod_left, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem boson_zero {L : ℕ} (κ : R) (i : Fin L) (v : MultiHeisenbergVOA R L κ) :
    prod (𝕜 := R) 0 (MultiHeisenbergVOA.J i) v = 0 := by
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]

/-- The energy operator of the tensor product acts on the first factor. -/
theorem energy_leftCurrent (a : V) (κ : Rˣ) (x : MultiHeisenbergVOA R 1 (κ : R))
    (c : (commutantOf R a).carrier) :
    energy (leftCurrent a (κ : R)) κ (x ⊗ₜ c) = energy (MultiHeisenbergVOA.J 0) κ x ⊗ₜ c := by
  rw [energy_apply, energy_apply]
  unfold leftCurrent
  rw [prod_left, prod_left, ← TensorProduct.smul_tmul']

/-- All vectors of the tensor product are nilpotent. -/
theorem exists_isNil_tensor (a : V) (κ : R)
    (t : MultiHeisenbergVOA R 1 κ ⊗[R] (commutantOf R a).carrier) :
    ∃ N, IsNil R (leftCurrent a κ) N t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
  | tmul x c =>
    have hx : x ∈ allWords R (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := κ) i) :=
      allWords_J κ ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, fun l _ => by
        have := annWord_smul (a := leftCurrent a κ) l (0 : R) (0 : _)
        rw [TensorProduct.zero_tmul]
        rwa [smul_zero, zero_smul] at this⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      rw [TensorProduct.add_tmul]
      exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
    | smul r x _ hx =>
      obtain ⟨N, hN⟩ := hx
      rw [← TensorProduct.smul_tmul']
      exact ⟨N, hN.smul r⟩
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      induction l with
      | nil =>
        refine ⟨1, fun l hl => ?_⟩
        cases l with
        | nil => exact absurd hl (by simp)
        | cons n l =>
          rw [annWord_cons, modeWord_nil]
          unfold leftCurrent
          rw [prod_left, prod_vac_nonneg _ _ (by omega), TensorProduct.zero_tmul]
          have := annWord_smul (a := leftCurrent a κ) l (0 : R) (0 : _)
          rwa [smul_zero, zero_smul] at this
      | cons p l ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨N + 1, ?_⟩
        have h1 := IsNil.create (leftCurrent_isCurrent a κ) hN p.2
        have h2 : p.1 = 0 := Subsingleton.elim _ _
        rw [modeWord_cons, h2]
        unfold leftCurrent at h1
        rwa [prod_left] at h1

/-! ### Injectivity -/

/-- The inverse of the energy on the words of positive energy. -/
def energyInv (κ : Rˣ) : MultiHeisenbergVOA R 1 (κ : R) →ₗ[R] MultiHeisenbergVOA R 1 (κ : R) :=
  (bosonBasis 1 (κ : R)).constr R fun m =>
    algebraMap ℚ R ((((letterList m).map fun p => p.2 + 1).sum : ℕ) : ℚ)⁻¹ •
      bosonBasis 1 (κ : R) m

/-- `D⁻¹D = 1 - |0⟩⟨0|`. -/
theorem energyInv_energy (κ : Rˣ) (x : MultiHeisenbergVOA R 1 (κ : R)) :
    energyInv κ (energy (MultiHeisenbergVOA.J 0) κ x) =
      x - MultiHeisenbergVOA.counit x • vac (𝕜 := R) := by
  have key : energyInv κ ∘ₗ energy (MultiHeisenbergVOA.J 0) κ =
      LinearMap.id - (LinearMap.toSpanSingleton R (MultiHeisenbergVOA R 1 (κ : R))
        (vac (𝕜 := R))) ∘ₗ MultiHeisenbergVOA.counit := by
    refine (bosonBasis 1 (κ : R)).ext fun m => ?_
    have hJ : (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) =
        fun _ : Fin 1 => MultiHeisenbergVOA.J 0 := by
      funext i; rw [Subsingleton.elim i 0]
    have h1 : energy (MultiHeisenbergVOA.J 0) κ (bosonBasis 1 (κ : R) m) =
        ((((letterList m).map fun p => p.2 + 1).sum : ℕ) : R) • bosonBasis 1 (κ : R) m := by
      rw [bosonBasis_apply, derivWord_eq, map_smul, hJ,
        energy_modeWord (boson_current (κ : R) 0) (boson_zero (κ : R) 0), smul_comm]
    rw [LinearMap.comp_apply, h1, map_smul, energyInv, Module.Basis.constr_basis, smul_smul,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply]
    by_cases hm : letterList m = []
    · -- the vacuum
      have h2 : bosonBasis 1 (κ : R) m = vac (𝕜 := R) := by
        rw [bosonBasis_apply, hm, derivWord_nil]
      rw [hm, List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul, zero_smul, h2,
        MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac, one_smul, sub_self]
    · obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hm
      have hc : MultiHeisenbergVOA.counit (bosonBasis 1 (κ : R) m) = 0 := by
        rw [bosonBasis_apply, derivWord_eq, map_smul, hpl, modeWord_cons,
          MultiHeisenbergVOA.counit_apply, MultiHeisenbergVOA.prod_J,
          MultiHeisenbergVOA.aMode_neg_val, map_mul, MvPolynomial.aeval_X, Pi.zero_apply, zero_mul,
          smul_zero]
      have h3 : (((letterList m).map fun p => p.2 + 1).sum : ℕ) ≠ 0 := by
        rw [hpl, List.map_cons, List.sum_cons]; omega
      have h4 : ((((letterList m).map fun p => p.2 + 1).sum : ℕ) : R) *
          algebraMap ℚ R ((((letterList m).map fun p => p.2 + 1).sum : ℕ) : ℚ)⁻¹ = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast h3),
          map_one]
      rw [hc, zero_smul, sub_zero, h4, one_smul]
  exact LinearMap.congr_fun key x

/-- A vector of energy zero in the tensor product lies in `1 ⊗ Com(a)`. -/
theorem exists_eq_vac_tmul (a : V) (κ : Rˣ)
    {t : MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier}
    (ht : energy (leftCurrent a (κ : R)) κ t = 0) :
    ∃ c : (commutantOf R a).carrier, t = vac (𝕜 := R) ⊗ₜ c := by
  let F : MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier →ₗ[R]
      (commutantOf R a).carrier :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ TensorProduct.map MultiHeisenbergVOA.counit LinearMap.id
  have key : ∀ t : MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier,
      TensorProduct.map (energyInv κ) LinearMap.id (energy (leftCurrent a (κ : R)) κ t) =
        t - vac (𝕜 := R) ⊗ₜ F t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x c =>
      rw [energy_leftCurrent, TensorProduct.map_tmul, energyInv_energy, TensorProduct.sub_tmul,
        LinearMap.id_apply]
      congr 1
      change _ = vac (𝕜 := R) ⊗ₜ[R] (MultiHeisenbergVOA.counit x • c)
      rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, TensorProduct.tmul_add]; abel
  refine ⟨F t, ?_⟩
  have h1 := key t
  rw [ht, map_zero] at h1
  exact (sub_eq_zero.mp h1.symm)

theorem decouplingHom_injective : Function.Injective (decouplingHom h) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨N, hN⟩ := exists_isNil_tensor a (κ : R) t
  induction N generalizing t with
  | zero => exact hN.eq_zero
  | succ N ih =>
    have h1 : ∀ n : ℕ, prod (𝕜 := R) ((n : ℤ) + 1) (leftCurrent a (κ : R)) t = 0 := by
      intro n
      refine ih _ ?_ (hN.step n)
      rw [VertexAlgHom.map_prod, ht, map_zero]
    obtain ⟨c, rfl⟩ := exists_eq_vac_tmul a κ (energy_eq_zero (leftCurrent_zero a (κ : R)) h1)
    rw [decouplingHom_vac_tmul] at ht
    have hc : c = 0 := Subtype.ext ht
    rw [hc, TensorProduct.tmul_zero]

/-! ### Surjectivity -/

theorem decouplingHom_energy
    (t : MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier) :
    decouplingHom h (energy (leftCurrent a (κ : R)) κ t) = energy a κ (decouplingHom h t) := by
  rw [energy_apply, energy_apply, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
    decouplingHom_leftCurrent]

/-- In the tensor product every vector is the sum of a vector of energy zero and a vector `D t'`. -/
theorem exists_energy_split
    (t : MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier) :
    ∃ t₀ t', energy (leftCurrent a (κ : R)) κ t₀ = 0 ∧
      t = t₀ + energy (leftCurrent a (κ : R)) κ t' := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x₀, x', h1, h2⟩ := hx
    obtain ⟨y₀, y', h3, h4⟩ := hy
    refine ⟨x₀ + y₀, x' + y', by rw [map_add, h1, h3, add_zero], ?_⟩
    rw [map_add]
    nth_rewrite 1 [h2, h4]
    abel
  | tmul x c =>
    refine ⟨(MultiHeisenbergVOA.counit x • vac (𝕜 := R)) ⊗ₜ c, energyInv κ x ⊗ₜ c, ?_, ?_⟩
    · rw [energy_leftCurrent, map_smul, energy_eq_zero (boson_zero (κ : R) 0) fun n =>
        prod_vac_nonneg _ _ (by omega), smul_zero, TensorProduct.zero_tmul]
    · -- `D` and `D⁻¹` commute
      have hc : energy (MultiHeisenbergVOA.J 0) κ (energyInv κ x) =
          energyInv κ (energy (MultiHeisenbergVOA.J 0) κ x) := by
        have key : energy (MultiHeisenbergVOA.J 0) κ ∘ₗ energyInv κ =
            energyInv κ ∘ₗ energy (MultiHeisenbergVOA.J 0) κ := by
          refine (bosonBasis 1 (κ : R)).ext fun m => ?_
          have hJ : (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) =
              fun _ : Fin 1 => MultiHeisenbergVOA.J 0 := by
            funext i; rw [Subsingleton.elim i 0]
          have h1 : energy (MultiHeisenbergVOA.J 0) κ (bosonBasis 1 (κ : R) m) =
              ((((letterList m).map fun p => p.2 + 1).sum : ℕ) : R) • bosonBasis 1 (κ : R) m := by
            rw [bosonBasis_apply, derivWord_eq, map_smul, hJ,
              energy_modeWord (boson_current (κ : R) 0) (boson_zero (κ : R) 0), smul_comm]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, map_smul]
          unfold energyInv
          rw [Module.Basis.constr_basis, map_smul, h1, smul_comm]
        exact LinearMap.congr_fun key x
      rw [energy_leftCurrent, hc, energyInv_energy, ← TensorProduct.add_tmul, add_sub_cancel]

include h0 in
theorem decouplingHom_surjective (hnil : ∀ v : V, ∃ N, IsNil R a N v) :
    Function.Surjective (decouplingHom h) := by
  have key : ∀ (N : ℕ) (v : V), IsNil R a N v → v ∈ LinearMap.range (decouplingHom h).toLinearMap := by
    intro N
    induction N with
    | zero => intro v hv; rw [hv.eq_zero]; exact zero_mem _
    | succ N ih =>
      intro v hv
      -- `D v` lies in the image
      have h1 : energy a κ v ∈ LinearMap.range (decouplingHom h).toLinearMap := by
        refine energy_mem h0 ?_ fun n => ih _ (hv.step n)
        rintro n _ ⟨t, rfl⟩
        refine ⟨prod (𝕜 := R) (-1 - (n : ℤ)) (leftCurrent a (κ : R)) t, ?_⟩
        change decouplingHom h (prod (𝕜 := R) _ _ t) = _
        rw [VertexAlgHom.map_prod, decouplingHom_leftCurrent]; rfl
      obtain ⟨t, ht⟩ := h1
      obtain ⟨t₀, t', h2, h3⟩ := exists_energy_split t
      have ht' : energy a κ v = decouplingHom h t₀ + energy a κ (decouplingHom h t') := by
        rw [← decouplingHom_energy, ← map_add, ← h3]; exact ht.symm
      -- `v - m'` commutes with `a`
      set m₀ := decouplingHom h t₀ with hm₀
      have h4 : energy a κ m₀ = 0 := by rw [hm₀, ← decouplingHom_energy, h2, map_zero]
      have h5 : ∀ n : ℕ, prod (𝕜 := R) ((n : ℤ) + 1) a m₀ = 0 := by
        intro n
        obtain ⟨M, hM⟩ := hnil (prod (𝕜 := R) ((n : ℤ) + 1) a m₀)
        refine eq_zero_of_energy h h0 hM (c := n + 1) (by omega) ?_
        have h6 := prod_energy h h0 ((n : ℤ) + 1) m₀ (κ := κ)
        rw [h4, map_zero] at h6
        rw [h6]; push_cast; rfl
      have h7 : energy a κ (v - decouplingHom h t') = m₀ := by rw [map_sub, ht']; abel
      have h8 : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a (v - decouplingHom h t') = 0 := by
        intro n
        cases n with
        | zero => exact h0 _
        | succ n =>
          have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          rw [e]
          obtain ⟨M, hM⟩ := hnil (prod (𝕜 := R) ((n : ℤ) + 1) a (v - decouplingHom h t'))
          refine eq_zero_of_energy h h0 hM (c := n + 1) (by omega) ?_
          have h6 := prod_energy h h0 ((n : ℤ) + 1) (v - decouplingHom h t') (κ := κ)
          rw [h7, h5] at h6
          rw [h6]; push_cast; rfl
      refine ⟨vac (𝕜 := R) ⊗ₜ (⟨v - decouplingHom h t', h8⟩ : (commutantOf R a).carrier) + t', ?_⟩
      change decouplingHom h _ = v
      rw [map_add, decouplingHom_vac_tmul, sub_add_cancel]
  intro v
  obtain ⟨N, hN⟩ := hnil v
  exact key N v hN

/-- **Decoupling of a free boson**: `H(κ) ⊗ Com(a) ≅ V`. -/
def decoupling (hnil : ∀ v : V, ∃ N, IsNil R a N v) : VertexAlgEquiv R
    (MultiHeisenbergVOA R 1 (κ : R) ⊗[R] (commutantOf R a).carrier) V where
  toLinearEquiv := LinearEquiv.ofBijective (decouplingHom h).toLinearMap
    ⟨decouplingHom_injective h, decouplingHom_surjective h h0 hnil⟩
  map_vac' := (decouplingHom h).map_vac
  map_prod' := (decouplingHom h).map_prod

theorem decoupling_tmul (hnil : ∀ v : V, ∃ N, IsNil R a N v)
    (x : MultiHeisenbergVOA R 1 (κ : R)) (c : (commutantOf R a).carrier) :
    decoupling h h0 hnil (x ⊗ₜ c) = prod (𝕜 := R) (-1) (heisenbergHom h x) c.1 := rfl

end Multiplication

end W1Infinity
