module

public import VertexAlgebraTools.Constructions.SuperQuotients
public import VertexAlgebraTools.WeylModules.Elimination

/-!
# The cohomology of the zero mode of an odd vector

Let `V` be a vertex superalgebra, and let `d` be an odd vector whose zero mode `D = d₍₀₎` has the square zero. The
operator `D` is an odd derivation of all products. So the closed vectors, `Dx = 0`, form a vertex subalgebra, and the
exact vectors `Dy` form an ideal in it. For the quotient see Duflo and Serganova, arXiv:math/0507198, and Gorelik and
Serganova, arXiv:1711.10149, §3. In this file the quotient is known: let `f : V' → V` be a homomorphism of vertex
superalgebras with values in the closed vectors, such that every closed vector `x` is `f(u) + Dy` with a unique `u`.

* `ReducesModExact f d x u`: **the vector `x` reduces to `u`**, that is `x = f(u) + d₍₀₎y` for a vector `y`.
* `IsOddCharge f d`: the vector `d` is odd, its zero mode has the square zero, and it annihilates the image of `f`. Then
  the relation `ReducesModExact f d` is compatible with all products (`IsOddCharge.reduces_prod`). It is always
  compatible with sums, multiples and derivatives (`ReducesModExact.add`, `ReducesModExact.smul`, `ReducesModExact.T`).
* `IsZeroModeCohomology f d`: moreover, every closed vector reduces to exactly one vector of `V'`. We call this vector
  the *reduct* of the closed vector (`IsZeroModeCohomology.reduct`). The map from the closed vectors to their reducts is
  a homomorphism of vertex superalgebras (`IsZeroModeCohomology.hom`). It maps `f(u)` to `u`, and its kernel consists of
  the exact vectors (`IsZeroModeCohomology.hom_eq_iff`). So `V'` is the cohomology of `D`.
* `LinearOPE.EliminationData.isZeroModeCohomology`: **a criterion.** Let `V = Voa D` and `V' = Voa D₁`, and let the zero
  mode of the odd vector `d` satisfy the hypotheses of the theorem on the elimination of generators (`EliminationData`).
  If it annihilates the image of `f`, then `IsZeroModeCohomology f d` holds.

*Proof.* For closed vectors `x = f(u) + Dy` and `v = f(w) + Dz` one has `(Dy)₍ₘ₎v = D(y₍ₘ₎v)` and
`f(u)₍ₘ₎Dz = ±D(f(u)₍ₘ₎z)`. So `x₍ₘ₎v` reduces to `u₍ₘ₎w`. For the criterion the existence of `u` is the theorem on the
elimination of generators. It also gives the uniqueness: if `f(u) = Dy`, then `Dy` belongs to the image of `f`, so
`y = f(u') + Dy'` by the same theorem, and `f(u) = Dy = 0`. The theorem says also that `f` is injective, so `u = 0`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

section Reduces

variable {K V V' : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup V'] [Module K V'] [VertexSuperAlgebra K V']

/-- **The vector `x` reduces to `u`**: it is the sum of `f(u)` and of a vector `d₍₀₎y`. -/
def ReducesModExact (f : VertexAlgHom K V' V) (d x : V) (u : V') : Prop := ∃ y, x = f u + prod (𝕜 := K) 0 d y

/-- The zero mode of the odd vector `d` has the square zero, and it annihilates the image of the homomorphism `f`. -/
structure IsOddCharge (f : VertexAlgHom K V' V) (d : V) : Prop where
  /-- The vector is odd. -/
  odd : proj (𝕜 := K) Parity.odd d = d
  /-- The square of the zero mode is zero. -/
  sq : ∀ v, prod (𝕜 := K) 0 d (prod (𝕜 := K) 0 d v) = 0
  /-- The zero mode annihilates the image of the homomorphism. -/
  apply_hom : ∀ u, prod (𝕜 := K) 0 d (f u) = 0

variable {f : VertexAlgHom K V' V} {d : V}

namespace ReducesModExact

variable {x x' : V} {u u' : V'}

/-- The image of `u` reduces to `u`. -/
theorem of_hom (u : V') : ReducesModExact f d (f u) u := ⟨0, by rw [map_zero, add_zero]⟩

/-- A vector `d₍₀₎y` reduces to zero. -/
theorem of_exact (y : V) : ReducesModExact f d (prod (𝕜 := K) 0 d y) 0 := ⟨y, by rw [map_zero, zero_add]⟩

/-- Zero reduces to zero. -/
protected theorem zero : ReducesModExact f d 0 0 := ⟨0, by rw [map_zero, map_zero, add_zero]⟩

/-- The vacuum reduces to the vacuum. -/
protected theorem vac : ReducesModExact f d (vac (𝕜 := K)) (vac (𝕜 := K)) := ⟨0, by rw [map_zero, add_zero, f.map_vac]⟩

/-- If `x` and `x'` reduce to `u` and `u'`, then `x + x'` reduces to `u + u'`. -/
theorem add (h : ReducesModExact f d x u) (h' : ReducesModExact f d x' u') : ReducesModExact f d (x + x') (u + u') := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨y', rfl⟩ := h'
  exact ⟨y + y', by rw [map_add, map_add, add_add_add_comm]⟩

/-- If `x` reduces to `u`, then `cx` reduces to `cu` for every number `c`. -/
theorem smul (c : K) (h : ReducesModExact f d x u) : ReducesModExact f d (c • x) (c • u) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨c • y, by rw [map_smul, map_smul, smul_add]⟩

/-- If `x` reduces to `u`, then `-x` reduces to `-u`. -/
theorem neg (h : ReducesModExact f d x u) : ReducesModExact f d (-x) (-u) := by
  rw [← neg_one_smul K x, ← neg_one_smul K u]; exact h.smul (-1)

/-- If `x` and `x'` reduce to `u` and `u'`, then `x - x'` reduces to `u - u'`. -/
theorem sub (h : ReducesModExact f d x u) (h' : ReducesModExact f d x' u') : ReducesModExact f d (x - x') (u - u') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

/-- If the vectors `x_i` reduce to the vectors `u_i`, then their sum reduces to the sum of the `u_i`. -/
theorem sum {ι : Type*} (s : Finset ι) {x : ι → V} {u : ι → V'} (h : ∀ i ∈ s, ReducesModExact f d (x i) (u i)) :
    ReducesModExact f d (∑ i ∈ s, x i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ReducesModExact.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `x` reduces to `u`, then so does the sum of `x` and of an exact vector. -/
theorem add_exact (h : ReducesModExact f d x u) (y : V) : ReducesModExact f d (x + prod (𝕜 := K) 0 d y) u := by
  have h1 := h.add (of_exact (f := f) (d := d) y)
  rwa [add_zero] at h1

/-- If `x` reduces to `u`, then the derivative of `x` reduces to the derivative of `u`. -/
protected theorem T (h : ReducesModExact f d x u) : ReducesModExact f d (T (𝕜 := K) x) (T (𝕜 := K) u) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨T (𝕜 := K) y, ?_⟩
  rw [map_add, f.map_T, prod_T_right, Int.cast_zero, zero_smul, add_zero]

/-- **Homomorphisms.** Let `g : V → W` and `g' : V' → W'` be homomorphisms with `g f = f₁ g'`. If `x` reduces to `u` for
`f` and `d`, then `g(x)` reduces to `g'(u)` for `f₁` and `g(d)`. -/
theorem map {W W' : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W'] [Module K W']
    [VertexSuperAlgebra K W'] {g : VertexAlgHom K V W} {g' : VertexAlgHom K V' W'} {f₁ : VertexAlgHom K W' W}
    (hg : ∀ u, g (f u) = f₁ (g' u)) (h : ReducesModExact f d x u) : ReducesModExact f₁ (g d) (g x) (g' u) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨g y, by rw [map_add, hg, g.map_prod]⟩

end ReducesModExact

namespace IsOddCharge

variable (h : IsOddCharge f d) {x x' v : V} {u u' : V'}
include h

/-- A vector that reduces to `u` is closed. -/
theorem closed (hx : ReducesModExact f d x u) : prod (𝕜 := K) 0 d x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_add, h.apply_hom, h.sq, add_zero]

/-- The zero mode of `d` on a product with a closed vector on the right: `d₍₀₎(y₍ₘ₎v) = (d₍₀₎y)₍ₘ₎v`. -/
theorem prod_closed (hv : prod (𝕜 := K) 0 d v = 0) (y : V) (m : ℤ) :
    prod (𝕜 := K) 0 d (prod (𝕜 := K) m y v) = prod (𝕜 := K) m (prod (𝕜 := K) 0 d y) v := by
  have key : ∀ r, prod (𝕜 := K) 0 d (prod (𝕜 := K) m (proj (𝕜 := K) r y) v) =
      prod (𝕜 := K) m (prod (𝕜 := K) 0 d (proj (𝕜 := K) r y)) v := fun r => by
    rw [prod_zero_deriv (𝕜 := K) v m h.odd (proj_self r y), hv, map_zero, smul_zero, add_zero]
  conv_lhs => rw [← proj_add (𝕜 := K) y]
  conv_rhs => rw [← proj_add (𝕜 := K) y]
  simp only [map_add, LinearMap.add_apply, key]

/-- The product of a closed vector and an exact vector is exact. -/
theorem exists_prod_exact (hx : prod (𝕜 := K) 0 d x = 0) (z : V) (m : ℤ) :
    ∃ w, prod (𝕜 := K) m x (prod (𝕜 := K) 0 d z) = prod (𝕜 := K) 0 d w := by
  have hr : ∀ r, prod (𝕜 := K) 0 d (proj (𝕜 := K) r x) = 0 := fun r => by
    have h1 := VertexAlgebraTools.zeroMode_proj h.odd r x
    rw [h1, hx, map_zero]
  have key : ∀ r, prod (𝕜 := K) m (proj (𝕜 := K) r x) (prod (𝕜 := K) 0 d z) =
      prod (𝕜 := K) 0 d (Parity.koszulSign K Parity.odd r • prod (𝕜 := K) m (proj (𝕜 := K) r x) z) := fun r => by
    rw [map_smul, prod_zero_deriv (𝕜 := K) z m h.odd (proj_self r x), hr, map_zero, LinearMap.zero_apply, zero_add,
      smul_smul, Parity.koszulSign_mul_self, one_smul]
  refine ⟨Parity.koszulSign K Parity.odd .even • prod (𝕜 := K) m (proj (𝕜 := K) .even x) z +
    Parity.koszulSign K Parity.odd .odd • prod (𝕜 := K) m (proj (𝕜 := K) .odd x) z, ?_⟩
  rw [map_add, ← key, ← key, ← LinearMap.add_apply, ← map_add, proj_add]

/-- **Products.** If `x` and `x'` reduce to `u` and `u'`, then `x₍ₘ₎x'` reduces to `u₍ₘ₎u'`. -/
theorem reduces_prod (hx : ReducesModExact f d x u) (hx' : ReducesModExact f d x' u') (m : ℤ) :
    ReducesModExact f d (prod (𝕜 := K) m x x') (prod (𝕜 := K) m u u') := by
  have h1 := h.closed hx'
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨y', hy'⟩ := hx'
  obtain ⟨w, hw⟩ := h.exists_prod_exact (h.apply_hom u) y' m
  refine ⟨w + prod (𝕜 := K) m y x', ?_⟩
  rw [map_add, LinearMap.add_apply, ← h.prod_closed h1, f.map_prod, map_add, ← hw]
  nth_rw 1 [hy']
  rw [map_add, add_assoc]

end IsOddCharge

/-- **The cohomology of the zero mode of `d` is `V'`.** The zero mode of the odd vector `d` has the square zero and
annihilates the image of `f : V' → V`, and every closed vector `x` is the sum of a vector `f(u)` and of an exact vector,
for exactly one vector `u`. -/
structure IsZeroModeCohomology (f : VertexAlgHom K V' V) (d : V) : Prop extends IsOddCharge f d where
  /-- Every closed vector reduces to a vector of `V'`. -/
  exists_reduces : ∀ x, prod (𝕜 := K) 0 d x = 0 → ∃ u, ReducesModExact f d x u
  /-- If `f(u)` is exact, then `u = 0`. -/
  eq_zero : ∀ u y, f u = prod (𝕜 := K) 0 d y → u = 0

namespace IsZeroModeCohomology

variable (h : IsZeroModeCohomology f d) {x : V} {u u' : V'}
include h

/-- A vector reduces to at most one vector. -/
theorem unique (hu : ReducesModExact f d x u) (hu' : ReducesModExact f d x u') : u = u' := by
  obtain ⟨y, hy⟩ := hu
  obtain ⟨y', hy'⟩ := hu'
  refine sub_eq_zero.mp (h.eq_zero (u - u') (y' - y) ?_)
  rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (prod (𝕜 := K) 0 d y'), ← hy, hy']

/-- **The vertex subalgebra of the closed vectors**, that is of the vectors `x` with `d₍₀₎x = 0`. -/
def closedAlgebra : VertexSubalgebra K V :=
  VertexAlgebraTools.zeroKer {d} fun _ hu => ⟨Parity.odd, Set.mem_singleton_iff.mp hu ▸ h.odd⟩

/-- The elements of the subalgebra of the closed vectors. -/
theorem mem_closedAlgebra : x ∈ h.closedAlgebra.carrier ↔ prod (𝕜 := K) 0 d x = 0 :=
  mem_zeroKer.trans (Set.forall_mem_singleton (P := fun u => prod (𝕜 := K) 0 u x = 0))

/-- **The reduct of a closed vector** `x`: the vector `u` with `x = f(u) + d₍₀₎y`. -/
def reduct (hx : prod (𝕜 := K) 0 d x = 0) : V' := (h.exists_reduces x hx).choose

/-- A closed vector reduces to its reduct. -/
theorem reduces_reduct (hx : prod (𝕜 := K) 0 d x = 0) : ReducesModExact f d x (h.reduct hx) :=
  (h.exists_reduces x hx).choose_spec

/-- A closed vector reduces to `u` if and only if `u` is its reduct. -/
theorem reduct_eq_iff (hx : prod (𝕜 := K) 0 d x = 0) : h.reduct hx = u ↔ ReducesModExact f d x u :=
  ⟨fun e => e ▸ h.reduces_reduct hx, fun hu => h.unique (h.reduces_reduct hx) hu⟩

/-- An element of the subalgebra of the closed vectors reduces to its reduct. -/
private theorem reduces_of_mem (x : h.closedAlgebra.carrier) :
    ReducesModExact f d x.1 (h.reduct (h.mem_closedAlgebra.mp x.2)) :=
  h.reduces_reduct (h.mem_closedAlgebra.mp x.2)

/-- **The reduction homomorphism** from the closed vectors to `V'`: it maps a closed vector to its reduct. -/
def hom : VertexAlgHom K h.closedAlgebra.carrier V' where
  toFun x := h.reduct (h.mem_closedAlgebra.mp x.2)
  map_add' x x' := by exact h.unique (h.reduces_of_mem _) ((h.reduces_of_mem x).add (h.reduces_of_mem x'))
  map_smul' c x := by exact h.unique (h.reduces_of_mem _) ((h.reduces_of_mem x).smul c)
  map_proj' r x := by
    refine h.unique (h.reduces_of_mem _) ?_
    obtain ⟨y, hy⟩ := h.reduces_of_mem x
    refine ⟨proj (𝕜 := K) (Parity.odd + r) y, ?_⟩
    change proj (𝕜 := K) r x.1 = _
    nth_rw 1 [hy]
    rw [map_add, f.map_proj, VertexAlgebraTools.zeroMode_proj h.odd, ← Parity.add_assoc, Parity.add_self,
      Parity.even_add]
    rfl
  map_vac' := by exact h.unique (h.reduces_of_mem _) ReducesModExact.vac
  map_T' x := by exact h.unique (h.reduces_of_mem _) (h.reduces_of_mem x).T
  map_prod' m x x' := by
    exact h.unique (h.reduces_of_mem _) (h.reduces_prod (h.reduces_of_mem x) (h.reduces_of_mem x') m)

/-- A closed vector `x` reduces to its image under the reduction homomorphism. -/
theorem reduces_hom (x : h.closedAlgebra.carrier) : ReducesModExact f d x.1 (h.hom x) := h.reduces_of_mem x

/-- The value of the reduction homomorphism on `x` is `u` if and only if `x` reduces to `u`. In particular the vector
`f(u)` is mapped to `u`, and the kernel consists of the vectors `d₍₀₎y`. -/
theorem hom_eq_iff {x : h.closedAlgebra.carrier} : h.hom x = u ↔ ReducesModExact f d x.1 u :=
  h.reduct_eq_iff (h.mem_closedAlgebra.mp x.2)

end IsZeroModeCohomology

end Reduces

/-! ### The criterion -/

section Criterion

variable {K G G₁ : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁}
  {f : VertexAlgHom K D₁.Voa D.Voa} {d : D.Voa}

/-- **A criterion for `IsZeroModeCohomology`.** Let `d` be an odd vector whose zero mode satisfies the hypotheses of the
theorem on the elimination of generators for the homomorphism `f` (`EliminationData`). If the zero mode annihilates the
image of `f`, then every closed vector is the sum of a vector `f(u)` and of an exact vector, and `u` is unique. -/
theorem LinearOPE.EliminationData.isZeroModeCohomology (E : EliminationData D D₁ f (prod (𝕜 := K) (V := D.Voa) 0 d))
    (hd : proj (𝕜 := K) Parity.odd d = d) (h : ∀ u, prod (𝕜 := K) 0 d (f u) = 0) : IsZeroModeCohomology f d where
  odd := hd
  sq := E.sq
  apply_hom := h
  exists_reduces x hx := by
    obtain ⟨u, y, e⟩ := E.exists_eq_add (x := x) ⟨0, by rw [hx, map_zero]⟩
    exact ⟨u, y, e⟩
  eq_zero u y hu := by
    -- the vector `d₍₀₎y` belongs to the image of `f`, so `y` is closed
    obtain ⟨u', y', e⟩ := E.exists_eq_add (x := y) ⟨u, hu.symm⟩
    have h1 : prod (𝕜 := K) 0 d y = 0 := by rw [e, map_add, h, zero_add]; exact E.sq y'
    exact E.injective (by rw [hu, h1, map_zero])

end Criterion

end VertexAlgebraTools
