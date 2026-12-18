import SolvedConjectures

/-! Run `lake env lean Audit.lean` to print the statements and the axioms they use. -/

#check @SpiderL5.zero_rotatable
#check @SpiderGeneral.zero_rotatable
#print axioms SpiderL5.zero_rotatable
#print axioms SpiderGeneral.zero_rotatable

-- Result 3: the proofs match the statements in `HyperbolicPolygons/Statement.lean`.
example : HyperbolicPolygons.LowerBoundStatement := fun n _ P h => HyperbolicPolygons.lower_bound n P h
example : HyperbolicPolygons.ConstructionStatement := fun n _ h => HyperbolicPolygons.construction n h
example : HyperbolicPolygons.MainStatement := fun n _ h => HyperbolicPolygons.main n h
#check @HyperbolicPolygons.main
#print axioms HyperbolicPolygons.main
