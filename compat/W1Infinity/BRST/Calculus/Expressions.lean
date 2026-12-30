module

public import VertexAlgebraTools.IndexCalculus.Expressions

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Expressions`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (Expr)
end W1Infinity.Calc

namespace W1Infinity.Calc.Expr
export VertexAlgebraTools.IndexCalculus.Expr (add delta der gen mul scale sign sum vac val val_add val_smul val_sub)
end W1Infinity.Calc.Expr

namespace W1Infinity.Calc.Expr.add
export VertexAlgebraTools.IndexCalculus.Expr.add (elim)
end W1Infinity.Calc.Expr.add

namespace W1Infinity.Calc.Expr.delta
export VertexAlgebraTools.IndexCalculus.Expr.delta (elim)
end W1Infinity.Calc.Expr.delta

namespace W1Infinity.Calc.Expr.der
export VertexAlgebraTools.IndexCalculus.Expr.der (elim)
end W1Infinity.Calc.Expr.der

namespace W1Infinity.Calc.Expr.gen
export VertexAlgebraTools.IndexCalculus.Expr.gen (elim)
end W1Infinity.Calc.Expr.gen

namespace W1Infinity.Calc.Expr.mul
export VertexAlgebraTools.IndexCalculus.Expr.mul (elim)
end W1Infinity.Calc.Expr.mul

namespace W1Infinity.Calc.Expr.scale
export VertexAlgebraTools.IndexCalculus.Expr.scale (elim)
end W1Infinity.Calc.Expr.scale

namespace W1Infinity.Calc.Expr.sign
export VertexAlgebraTools.IndexCalculus.Expr.sign (elim)
end W1Infinity.Calc.Expr.sign

namespace W1Infinity.Calc.Expr.sum
export VertexAlgebraTools.IndexCalculus.Expr.sum (elim)
end W1Infinity.Calc.Expr.sum

namespace W1Infinity.Calc.Expr.vac
export VertexAlgebraTools.IndexCalculus.Expr.vac (elim)
end W1Infinity.Calc.Expr.vac

namespace W1Infinity.Calc.Poly
export VertexAlgebraTools.IndexCalculus.Poly (ev_const ev_hAdd ev_hMul ev_hSub ev_ofNat ev_one)
end W1Infinity.Calc.Poly
