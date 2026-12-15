/-
Copyright (c) 2026 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Clementi.Graph.Transitive.Bouwer
public import Clementi.Graph.Transitive.Holt

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Relationship between Bouwer graphs and the Holt graph

"Ronald Foster has pointed out to me that the 27-vertex graph described here can be obtained from
Bouwer's 54-vertex graph by identifying pairs of diametrically opposed vertices." — Peter G. Doyle,
"[A 27-vertex graph that is vertex-transitive and edge-transitive but not
1-transitive](https://arxiv.org/abs/math/0703861)"
-/

public section

namespace SimpleGraph

/-- `holtGraph` can be obtained from `bouwerGraph 1 6 9` by identifying antipodes
(the antipode of `(a, v)` is `(a + 3, v - 2 ^ a)`). -/
def bouwerHoltHom : bouwerGraph 1 6 9 →g holtGraph where
  toFun | (a, v) => (Fin.ofNat 9 ((3 * a.val + 4) * (v 0).val + a.val + a.val / 2),
    Fin.ofNat 3 (6 - a.val))
  map_rel' := by
    simp only [bouwerGraph_adj, Prod.forall, holtGraph_adj, Fin.exists_fin_one]
    decide +kernel

end SimpleGraph
