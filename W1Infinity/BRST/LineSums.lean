module

public import W1Infinity.BRST.BosonFields
public import W1Infinity.BRST.LineSystems
public import W1Infinity.BRST.OneIndex
public import W1Infinity.Boxes.CornerCoproduct

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The fields `J`, `T`, `V` for several indices

The limit of large level uses the free field algebra with one current `h_a` and one pair `y_a`, `x_a` for every index
`a = 1, …, n` (`linesOPE p κ`, `κ = -ε₁ε₂`). For one index there are explicit fields `J`, `T`, `V` (`line`), and a
homomorphism from `W_{1+∞}` that has these values (`exists_line_hom`). This file adds the indices one after the other.

* `join s ψ χ t t'` is the formula for the coproduct of `J`, `T`, `V`, for two commuting triples `t`, `t'` of fields
  in one algebra. `lines ε₁ ε₂ e n p φ` is the triple for `n` indices, defined by induction with `join`. The triple
  `boson c j` belongs to one free boson `j`. These definitions make sense over every base ring, also for `ε₁ = 0`, and
  they are compatible with homomorphisms and with a change of the base ring (`map_join`, `map_lines`, `map_boson`).
* `IsRealization hε ψ b t` means: there is a homomorphism from `W_{1+∞}` of the level `ψ` that maps `J`, `T`, `V` to the
  triple `t`, its kernel contains the ideal of the box `b`, and `ψ` and `b` satisfy the truncation condition
  `σ₃ψ + h_b = 0`. Here `hε` says that `ε₁`, `ε₂` are linearly independent over `ℚ`.
* `isRealization_lines`: the triple for `n` indices is a realization of the level `d/(ε₂ε₃)`, where `d` is the
  superdimension, for the box `(L, N, N)`.
* `boxIdeal_le_ker_mulHom_coprod`: let `f`, `f'` be two homomorphisms from `W_{1+∞}` with commuting images whose kernels
  contain the ideals of the boxes `b`, `b'`. Then the kernel of their sum in the sense of the coproduct contains the
  ideal of `b + b'`.

*Proof of* `isRealization_lines`. Levels and boxes of realizations are additive (`IsRealization.join`). If the images of
`J`, `T`, `V` under two homomorphisms commute, then all images commute, because these fields generate `W_{1+∞}`
(`hom_comm`). So there is a homomorphism `W(ψ) ⊗ W(χ) → A`, `a ⊗ b ↦ a₍₋₁₎b`, and one composes it with the coproduct.
For the kernel, let `φ`, `φ'` be realizations whose kernels are equal to the ideals of `b` and `b'`. The two
homomorphisms factor through `φ` and `φ'`, as linear maps. So the kernel contains the kernel of `(φ ⊗ φ')Δ`, and this is
the ideal of the box `b + b'` (`ker_tensorHom_coprod_add`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LevelLimit

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### Triples of fields -/

section Triples

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

local infixr:75 " ⊙ " => prod (𝕜 := R) (V := W) (-1)
local notation "∂" => T (𝕜 := R) (V := W)

/-- The fields `J`, `T`, `V` for one index of the parity `q`. -/
def line (q : Parity) (ε₁ ε₂ e : R) (h y x : W) : Fin 3 → W :=
  ![lineJ ε₂ e h y x, lineT q ε₁ ε₂ e h y x, lineV q ε₁ ε₂ e h y x]

/-- The fields `j`, `c jj/2`, `c² jjj/3` for a current `j`. If the level of `j` is `κ` and `c = 1/κ`, these are the
images of `J`, `T`, `V` in one free boson. -/
def boson (c : R) (j : W) : Fin 3 → W :=
  ![j, (oneHalf R * c) • j ⊙ j, (algebraMap ℚ R (1 / 3) * c ^ 2) • j ⊙ j ⊙ j]

/-- The coproduct formula for two commuting triples `(J, T, V)` in the same algebra. Here `s = σ₃`, and `ψ`, `χ` are the
levels. -/
def join (s ψ χ : R) (t t' : Fin 3 → W) : Fin 3 → W :=
  ![t 0 + t' 0,
    t 1 + t' 1 + (oneHalf R * s * ψ) • ∂ (t' 0) - (oneHalf R * s * χ) • ∂ (t 0),
    t 2 + t' 2 + (oneHalf R * s) • (t 0 ⊙ ∂ (t' 0) - ∂ (t 0) ⊙ t' 0) + (oneHalf R * s * ψ) • ∂ (t' 1) -
      (oneHalf R * s * χ) • ∂ (t 1) + (algebraMap ℚ R (1 / 12) * s ^ 2 * (χ * (χ - ψ))) • ∂ (∂ (t 0)) +
      (algebraMap ℚ R (1 / 12) * s ^ 2 * (ψ * (ψ - χ))) • ∂ (∂ (t' 0))]

/-- The fields `J`, `T`, `V` for `n` indices with the parities `p`: the sum of the indices in the sense of the
coproduct. -/
def lines (ε₁ ε₂ e : R) : (n : ℕ) → (Fin n → Parity) → (Fin n ⊕ (Fin n ⊕ Fin n) → W) → Fin 3 → W
  | 0, _, _ => 0
  | n + 1, p, φ => join (sigma₃ ε₁ ε₂) (sdim R (fun i => p (Fin.castSucc i)) * e) (sgn R (p (Fin.last n)) * e)
      (lines ε₁ ε₂ e n (fun i => p (Fin.castSucc i))
        fun a => φ (Sum.map Fin.castSucc (Sum.map Fin.castSucc Fin.castSucc) a))
      (line (p (Fin.last n)) ε₁ ε₂ e (φ (.inl (Fin.last n))) (φ (.inr (.inr (Fin.last n))))
        (φ (.inr (.inl (Fin.last n)))))

end Triples

/-- The superdimension is compatible with ring homomorphisms. -/
theorem map_sdim {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] (f : R →+* S) (p : I → Parity) :
    f (sdim R p) = sdim S p := by simp only [sdim, map_sum, map_sgn]

section Natural

variable {R S W W' : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup W'] [Module S W'] [VertexSuperAlgebra S W']
  {Φ : W →ₛₗ[σ] W'} (hΦ : IsSemilinearHom Φ)

include hΦ

/-- The triple for one index is compatible with homomorphisms and base change. -/
private theorem map_line (q : Parity) (ε₁ ε₂ e : R) (h y x : W) (i : Fin 3) :
    Φ (line q ε₁ ε₂ e h y x i) = line q (σ ε₁) (σ ε₂) (σ e) (Φ h) (Φ y) (Φ x) i := by
  fin_cases i
  · simp [line, lineJ, hΦ.map_prod]
  · simp [line, lineT, hΦ.map_prod, hΦ.map_T, oneHalf, map_sgn, map_ofNat σ]
  · simp [line, lineV, hΦ.map_prod, hΦ.map_T, oneHalf, map_sgn, map_ofNat σ]

/-- The triple of a current is compatible with homomorphisms and base change. -/
theorem map_boson (c : R) (j : W) (i : Fin 3) : Φ (boson c j i) = boson (σ c) (Φ j) i := by
  fin_cases i <;> simp [boson, hΦ.map_prod, oneHalf]

/-- The sum of two triples is compatible with homomorphisms and base change. -/
theorem map_join (s ψ χ : R) (t t' : Fin 3 → W) (i : Fin 3) :
    Φ (join s ψ χ t t' i) = join (σ s) (σ ψ) (σ χ) (fun j => Φ (t j)) (fun j => Φ (t' j)) i := by
  fin_cases i
  · simp [join]
  · simp [join, hΦ.map_T, oneHalf]
  · simp [join, hΦ.map_prod, hΦ.map_T, oneHalf]

/-- The triple for `n` indices is compatible with homomorphisms and base change. -/
theorem map_lines (ε₁ ε₂ e : R) : ∀ (n : ℕ) (p : Fin n → Parity) (φ : Fin n ⊕ (Fin n ⊕ Fin n) → W) (i : Fin 3),
    Φ (lines ε₁ ε₂ e n p φ i) = lines (σ ε₁) (σ ε₂) (σ e) n p (fun a => Φ (φ a)) i
  | 0, _, _, _ => map_zero Φ
  | n + 1, p, φ, i => by
    simp only [lines, map_join hΦ, map_lines ε₁ ε₂ e n, map_line hΦ, map_sigma₃, map_mul, map_sdim, map_sgn]

end Natural

section Lift

variable {R G W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The triple for one index in a universal algebra is mapped to the triple of the images of the fields. -/
private theorem lift_line {D : LinearOPE R G} {φ : G → W} (h : HasOPE D φ) (q : Parity) (ε₁ ε₂ e : R) (a b c : G)
    (i : Fin 3) : h.lift (line q ε₁ ε₂ e (Voa.gen D a) (Voa.gen D b) (Voa.gen D c) i) =
      line q ε₁ ε₂ e (φ a) (φ b) (φ c) i := by
  have h1 : ∀ a, h.lift.toLinearMap (Voa.gen D a) = φ a := h.lift_gen
  refine (map_line (isSemilinearHom_of_hom h.lift) q ε₁ ε₂ e _ _ _ i).trans ?_
  simp only [h1, RingHom.id_apply]

/-- The triple for `n` indices in a universal algebra is mapped to the triple of the images of the fields. -/
theorem lift_lines {n : ℕ} {D : LinearOPE R (Fin n ⊕ (Fin n ⊕ Fin n))} {φ : Fin n ⊕ (Fin n ⊕ Fin n) → W}
    (h : HasOPE D φ) (ε₁ ε₂ e : R) (p : Fin n → Parity) (i : Fin 3) :
    h.lift (lines ε₁ ε₂ e n p (Voa.gen D) i) = lines ε₁ ε₂ e n p φ i := by
  have h1 : ∀ a, h.lift.toLinearMap (Voa.gen D a) = φ a := h.lift_gen
  refine (map_lines (isSemilinearHom_of_hom h.lift) ε₁ ε₂ e n p _ i).trans ?_
  simp only [h1, RingHom.id_apply]

end Lift

/-! ### Realizations and their sums -/

section Realization

open W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {F W : Type*} [Field F] [Algebra ℚ F] [AddCommGroup W] [Module F W] [VertexSuperAlgebra F W] {ε₁ ε₂ ψ χ : F}

/-- The triple `t` consists of the images of `J`, `T`, `V` under a homomorphism from `W_{1+∞}` of the level `ψ` to the
even part of `W`. The kernel of the homomorphism contains the ideal of the box `b`, and `σ₃ψ + h_b = 0`. -/
structure IsRealization (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : F) (b : Box) (t : Fin 3 → W) : Prop where
  /-- The truncation condition for the level and the box. -/
  level : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0
  /-- The homomorphism from `W_{1+∞}`. -/
  exists_hom : ∃ f : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) (evenPart F W).carrier,
    (∀ i, (f (W1Inf.lowSpin ε₁ ε₂ ψ i)).1 = t i) ∧ boxIdeal hε ψ b ≤ LinearMap.ker f.toLinearMap

section Even

variable {A : Type*} [AddCommGroup A] [Module F A] [VertexAlgebra F A]

/-- If a vertex subalgebra contains the images of generators of `V`, it contains the image of `V`. -/
private theorem hom_mem {V ι : Type*} [AddCommGroup V] [Module F V] [VertexAlgebra F V] {u : ι → V}
    (hu : vertexClosure F (Set.range u) = ⊤) (S : VertexSubalgebra F A) (f : VertexAlgHom F V A)
    (h : ∀ i, f (u i) ∈ S.carrier) (x : V) : f x ∈ S.carrier := by
  have h1 : vertexClosure F (Set.range u) ≤ S.carrier.comap f.toLinearMap := by
    refine vertexClosure_le ⟨?_, ?_, fun n x y hx hy => ?_⟩
    · change f (vac (𝕜 := F)) ∈ S.carrier
      rw [f.map_vac]; exact S.vac_mem'
    · rintro _ ⟨i, rfl⟩; exact h i
    · change f (prod (𝕜 := F) n x y) ∈ S.carrier
      rw [f.map_prod]; exact S.prod_mem' n hx hy
  rw [hu] at h1
  exact h1 Submodule.mem_top

/-- Let `u` and `v` generate the vertex algebras `V` and `V'`. If the images of these generators under two homomorphisms
commute, then the images of `V` and `V'` commute. -/
theorem hom_comm {V V' ι ι' : Type*} [AddCommGroup V] [Module F V] [VertexAlgebra F V] [AddCommGroup V'] [Module F V']
    [VertexAlgebra F V'] {u : ι → V} {v : ι' → V'} (hu : vertexClosure F (Set.range u) = ⊤)
    (hv : vertexClosure F (Set.range v) = ⊤) (f : VertexAlgHom F V A) (f' : VertexAlgHom F V' A)
    (h : ∀ i j (n : ℕ), prod (𝕜 := F) (n : ℤ) (f (u i)) (f' (v j)) = 0) (x : V) (y : V') (n : ℕ) :
    prod (𝕜 := F) (n : ℤ) (f x) (f' y) = 0 := by
  have h1 : ∀ i (n : ℕ), prod (𝕜 := F) (n : ℤ) (f' y) (f (u i)) = 0 := fun i =>
    W1Infinity.prod_nonneg_symm (hom_mem hv (commutantOf F (f (u i))) f' (h i) y)
  exact W1Infinity.prod_nonneg_symm (hom_mem hu (commutantOf F (f' y)) f h1 x) n

/-- The values of the homomorphism `(f · f') ∘ Δ` on `J`, `T`, `V`, where `Δ` is the coproduct, `f` and `f'` are two
homomorphisms with commuting images, and `(f · f')(x ⊗ y) = f(x)₍₋₁₎f'(y)`. -/
private theorem mulHom_coprod_lowSpin (f : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) A) (f' : VertexAlgHom F (W1Inf F ε₁ ε₂ χ) A)
    (hc : ∀ x y (n : ℕ), prod (𝕜 := F) (n : ℤ) (f x) (f' y) = 0) (i : Fin 3) :
    mulHom f f' hc (coprod ε₁ ε₂ ψ χ (W1Inf.lowSpin ε₁ ε₂ (ψ + χ) i)) = join (sigma₃ ε₁ ε₂) ψ χ
      (fun j => f (W1Inf.lowSpin ε₁ ε₂ ψ j)) (fun j => f' (W1Inf.lowSpin ε₁ ε₂ χ j)) i := by
  fin_cases i
  · change mulHom f f' hc (coprod ε₁ ε₂ ψ χ (J ε₁ ε₂ (ψ + χ))) = _
    rw [coprod_J]
    simp [mulHom_tmul, join, W1Inf.lowSpin, vac_neg_one, prod_neg_one_vac]
  · change mulHom f f' hc (coprod ε₁ ε₂ ψ χ (stress ε₁ ε₂ (ψ + χ))) = _
    rw [coprod_stress]
    simp [mulHom_tmul, join, W1Inf.lowSpin, vac_neg_one, prod_neg_one_vac, half, oneHalf]
  · change mulHom f f' hc (coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ))) = _
    have e : half F * half F * third F = algebraMap ℚ F (1 / 12) := by
      rw [half, third, ← map_mul, ← map_mul]; norm_num
    rw [coprod_spin3, e]
    simp [mulHom_tmul, join, W1Inf.lowSpin, vac_neg_one, prod_neg_one_vac, half, oneHalf]

/-- If the kernels of `f` and `f'` contain the ideals of the boxes `b` and `b'`, then the kernel of `(f · f') ∘ Δ`
contains the ideal of the box `b + b'`. -/
theorem boxIdeal_le_ker_mulHom_coprod (hε : LinearIndependent ℚ ![ε₁, ε₂]) {b b' : Box}
    (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (hb' : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ b' = 0)
    (f : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) A) (f' : VertexAlgHom F (W1Inf F ε₁ ε₂ χ) A)
    (hf : boxIdeal hε ψ b ≤ LinearMap.ker f.toLinearMap) (hf' : boxIdeal hε χ b' ≤ LinearMap.ker f'.toLinearMap)
    (hc : ∀ x y (n : ℕ), prod (𝕜 := F) (n : ℤ) (f x) (f' y) = 0) : boxIdeal hε (ψ + χ) (b + b') ≤
      LinearMap.ker ((mulHom f f' hc).comp (coprod ε₁ ε₂ ψ χ)).toLinearMap := fun x hx => by
  -- both homomorphisms factor through realizations whose kernels are equal to the ideals of the boxes
  obtain ⟨_, _, _, _, φ, _, k⟩ := exists_isEnergyGraded_ker_eq hε hb
  obtain ⟨_, _, _, _, φ', _, k'⟩ := exists_isEnergyGraded_ker_eq hε hb'
  obtain ⟨m, hm⟩ := exists_comp_eq_of_ker_le (k.le.trans hf)
  obtain ⟨m', hm'⟩ := exists_comp_eq_of_ker_le (k'.le.trans hf')
  have h1 : ∀ u, mulHom f f' hc u = TensorProduct.lift (prod (𝕜 := F) (V := A) (-1))
      (TensorProduct.map m m' (tensorHom φ φ' u)) := fun u => by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [mulHom_tmul, tensorHom_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul]
      exact congrArg₂ (fun a b => prod (𝕜 := F) (-1) a b) (LinearMap.congr_fun hm u).symm
        (LinearMap.congr_fun hm' v).symm
  rw [← ker_tensorHom_coprod_add hε k k'] at hx
  have h2 : tensorHom φ φ' (coprod ε₁ ε₂ ψ χ x) = 0 := hx
  change mulHom f f' hc (coprod ε₁ ε₂ ψ χ x) = 0
  rw [h1, h2, map_zero, map_zero]

end Even

/-- **The sum of two realizations.** If two triples of fields commute and are realizations of the levels `ψ`, `χ` for
the boxes `b`, `b'`, then their sum in the sense of the coproduct is a realization of the level `ψ + χ` for the box
`b + b'`. -/
private theorem IsRealization.join {hε : LinearIndependent ℚ ![ε₁, ε₂]} {b b' : Box} {t t' : Fin 3 → W}
    (h : IsRealization hε ψ b t) (h' : IsRealization hε χ b' t')
    (hc : ∀ i j (n : ℕ), prod (𝕜 := F) (n : ℤ) (t i) (t' j) = 0) :
    IsRealization hε (ψ + χ) (b + b') (join (sigma₃ ε₁ ε₂) ψ χ t t') := by
  obtain ⟨hb, f, hf, kf⟩ := h
  obtain ⟨hb', f', hf', kf'⟩ := h'
  have hc' := hom_comm (vertexClosure_lowSpin ε₁ ε₂ ψ) (vertexClosure_lowSpin ε₁ ε₂ χ) f f' fun i j n =>
    Subtype.ext (by
      change prod (𝕜 := F) (n : ℤ) (f _).1 (f' _).1 = 0
      rw [hf, hf', hc])
  refine ⟨by rw [boxWeight_add]; linear_combination hb + hb', (mulHom f f' hc').comp (coprod ε₁ ε₂ ψ χ), fun i => ?_,
    boxIdeal_le_ker_mulHom_coprod hε hb hb' f f' kf kf' hc'⟩
  rw [hom_comp_apply, mulHom_coprod_lowSpin]
  refine (map_join (isSemilinearHom_of_hom (evenPart F W).valHom) _ _ _ _ _ i).trans ?_
  exact congrArg₂ (fun t t' => LevelLimit.join (sigma₃ ε₁ ε₂) ψ χ t t' i) (funext hf) (funext hf')

end Realization

/-! ### Several indices -/

section Lines

open W1Inf W1Infinity.Fock

/-- The number of even indices is additive. -/
private theorem evenCount_succ {n : ℕ} (p : Fin (n + 1) → Parity) : evenCount p =
    evenCount (fun i => p (Fin.castSucc i)) + evenCount fun _ : Unit => p (Fin.last n) := by
  simp only [evenCount, Finset.card_filter, Fin.sum_univ_castSucc, Finset.univ_unique, Finset.sum_singleton]

/-- The number of odd indices is additive. -/
private theorem oddCount_succ {n : ℕ} (p : Fin (n + 1) → Parity) : oddCount p =
    oddCount (fun i => p (Fin.castSucc i)) + oddCount fun _ : Unit => p (Fin.last n) := by
  simp only [oddCount, Finset.card_filter, Fin.sum_univ_castSucc, Finset.univ_unique, Finset.sum_singleton]

/-- The box of `n + 1` indices is the sum of the boxes of the first `n` indices and of the last one. -/
theorem cosetBox_succ {n : ℕ} (p : Fin (n + 1) → Parity) : cosetBox p =
    cosetBox (fun i => p (Fin.castSucc i)) + cosetBox fun _ : Unit => p (Fin.last n) := by
  funext i
  fin_cases i <;> simp [cosetBox, evenCount_succ, oddCount_succ]

variable {F W : Type*} [Field F]

/-- The truncation condition for the box `(L, N, N)` of a set of indices: `σ₃ψ + h_b = 0` for `ψ = (N - L)/(ε₂ε₃)`. -/
private theorem sigma₃_mul_add_cosetBox {I : Type*} [Fintype I] (p : I → Parity) {ε₁ ε₂ ε₃ : Fˣ}
    (h : (ε₁ : F) + ε₂ + ε₃ = 0) :
    sigma₃ (ε₁ : F) ε₂ * (sdim F p / ((ε₂ : F) * ε₃)) + boxWeight (ε₁ : F) ε₂ (cosetBox p) = 0 := by
  have h3 : eps₃ (ε₁ : F) ε₂ = ε₃ := by unfold eps₃; linear_combination -h
  have h4 : sigma₃ (ε₁ : F) ε₂ * (sdim F p / ((ε₂ : F) * ε₃)) = ε₁ * sdim F p := by
    rw [sigma₃, h3]
    field_simp
  rw [h4, sdim_eq]
  simp only [boxWeight, cosetBox, h3, Matrix.cons_val]
  linear_combination (evenCount p : F) * h

variable [Algebra ℚ F] [AddCommGroup W] [Module F W] [VertexSuperAlgebra F W] {ε₁ ε₂ ε₃ : Fˣ}

/-- At the level zero the triple `0` is a realization for the box `0`. This is the case of zero bosons. -/
private theorem isRealization_zero (hε : LinearIndependent ℚ ![(ε₁ : F), ε₂]) :
    IsRealization hε 0 0 (0 : Fin 3 → W) := by
  obtain ⟨f, hf, kf⟩ := exists_bosonFields_hom (W := W) hε 0 (j := Fin.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ (ψ := 0) (by simp)
  have hg : ∀ s, f (gen (ε₁ : F) ε₂ 0 s) = 0 := fun s => Subtype.ext (hf s)
  have hT : f (stress (ε₁ : F) ε₂ 0) = 0 := by
    unfold stress
    simp [map_sub, map_smul, hg]
  have hV : f (spin3 (ε₁ : F) ε₂ 0) = 0 := by
    unfold spin3
    simp [map_sub, map_add, map_smul, hg, hT]
  have h : ∀ i, f (W1Inf.lowSpin (ε₁ : F) ε₂ 0 i) = 0 := fun i => by
    fin_cases i
    exacts [hg 0, hT, hV]
  refine ⟨by rw [boxWeight_zero, mul_zero, add_zero], f, fun i => congrArg Subtype.val (h i), ?_⟩
  rwa [show (![0, 0, (0 : ℕ)] : Box) = 0 by funext i; fin_cases i <;> rfl] at kf

/-- **Several indices.** Let `φ` be the fields `h_a`, `x_a`, `y_a` of `n` lines in a vertex superalgebra `W ≠ 0`. The
current `h_a` has the level `-ε₁ε₂` for even and `ε₁ε₂` for odd indices. Then the triple `lines` is a realization of the
level `d/(ε₂ε₃)`, where `d = N - L` is the superdimension, for the box `(L, N, N)`. -/
theorem isRealization_lines (h : (ε₁ : F) + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![(ε₁ : F), ε₂])
    (hv : vac (𝕜 := F) (V := W) ≠ 0) : ∀ (n : ℕ) (p : Fin n → Parity) {φ : Fin n ⊕ (Fin n ⊕ Fin n) → W}
      (_ : HasOPE (linesOPE p (-((ε₁ : F) * ε₂))) φ),
      IsRealization hε (sdim F p / ((ε₂ : F) * ε₃)) (cosetBox p) (lines (ε₁ : F) ε₂ ((ε₂ : F) * ε₃)⁻¹ n p φ)
  | 0, p, φ, _ => by
    rw [show sdim F p / ((ε₂ : F) * ε₃) = 0 by rw [sdim, Finset.univ_eq_empty, Finset.sum_empty, zero_div],
      show cosetBox p = 0 by funext i; fin_cases i <;> simp [cosetBox, evenCount, oddCount]]
    exact isRealization_zero hε
  | n + 1, p, φ, hφ => by
    -- the first `n` indices and the last one
    have h₁ := linesOPE_restrict hφ (Fin.castSucc_injective n)
    have h₂ := linesOPE_restrict hφ (e := fun _ : Unit => Fin.last n) (Function.injective_of_subsingleton _)
    have r₁ := isRealization_lines h hε hv n _ h₁
    have r₂ : IsRealization hε (sgn F (p (Fin.last n)) / ((ε₂ : F) * ε₃)) (cosetBox fun _ : Unit => p (Fin.last n))
        (line (p (Fin.last n)) (ε₁ : F) ε₂ ((ε₂ : F) * ε₃)⁻¹ (φ (.inl (Fin.last n))) (φ (.inr (.inr (Fin.last n))))
          (φ (.inr (.inl (Fin.last n))))) := by
      rw [show sgn F (p (Fin.last n)) = sdim F fun _ : Unit => p (Fin.last n) by rw [sdim, Fintype.sum_unique]]
      obtain ⟨f, hJ, hT, hV, kf⟩ := exists_line_hom (p (Fin.last n)) h
        (inv_mul_cancel₀ (mul_ne_zero ε₂.ne_zero ε₃.ne_zero)) (div_eq_mul_inv _ _) hε h₂ hv
      refine ⟨sigma₃_mul_add_cosetBox _ h, f, fun i => ?_, kf.ge⟩
      fin_cases i
      exacts [hJ, hT, hV]
    -- the two triples commute, because they belong to different indices
    have key := r₁.join r₂ fun i j m => by
      rw [← lift_lines h₁]
      refine (congrArg _ (lift_line h₂ _ _ _ _ (.inl ()) (.inr (.inr ())) (.inr (.inl ())) j)).symm.trans
        (lift_comm h₁ h₂ (fun a b => linesOPE_comm hφ ?_) _ _ m)
      rcases a with a | a | a <;> rcases b with b | b | b <;> exact (Fin.castSucc_lt_last a).ne
    have hd : sdim F p = sdim F (fun i => p (Fin.castSucc i)) + sgn F (p (Fin.last n)) := Fin.sum_univ_castSucc _
    rw [cosetBox_succ, hd, add_div, lines, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact key

end Lines

end W1Infinity.BRST.LevelLimit
