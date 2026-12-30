import TwoMarks

open Parry
#print Parry.Same
#print Parry.Hit
#print Parry.Attractor
#print Parry.Minimum
#print Parry.substitution
#print Parry.iterateWord

#check Parry.substitutionTheorem
#check Parry.parryLimit
#check Parry.allPrefixes
#check Parry.earlyPair
#check Parry.latePair
#check Parry.earlyFails
#check Parry.lateFails
#check Parry.onlyOverlap
#print axioms Parry.onlyOverlap
#print axioms Parry.parryLimit
#print axioms Parry.substitutionTheorem
#print axioms Parry.literalBlocks
#print axioms Parry.limitPrefix
#print axioms Parry.binaryParry
#print axioms Parry.allPrefixes
#print axioms Parry.earlyPair
#print axioms Parry.latePair
#print axioms Parry.earlyFails
#print axioms Parry.lateFails

example : (iterateWord 3 1 2 [false]).map Bool.toNat =
    [0,0,0,1,0,0,0,1,0,0,0,1,0,1] := by decide
example : (a (constant 3 1 (by decide) (by decide)) 1,
           b (constant 3 1 (by decide) (by decide)) 1,
           e (constant 3 1 (by decide) (by decide)) 1,
           L (constant 3 1 (by decide) (by decide)) 2,
           T (constant 3 1 (by decide) (by decide)) 1) = (5,12,2,14,23) := by decide
