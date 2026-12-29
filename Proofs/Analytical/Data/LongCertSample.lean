import LongCert
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace LongCert
def A01inputs : List (Nat × Nat × List Int) := [
  (0,4,[0, 14553000, 21829500, 29106000, 43659000]),
  (0,4,[0, -48510000, -50935500, -67914000, -58212000]),
  (0,4,[0, -31531500, -36382500, -48510000, -50935500]),
  (0,4,[0, -7276500, -4365900, -5821200, 4365900]),
  (0,4,[0, -9702000, -10187100, -13582800, -11642400]),
  (0,4,[0, -5742000, -5494500, -7326000, -4752000]),
  (0,4,[0, -6385500, -7239375, -9652500, -9801000]),
  (0,4,[0, 269500, 2223375, 2964500, 8085000]),
  (0,4,[0, -1724800, -1131900, -1509200, 646800]),
  (0,4,[0, -1411200, -926100, -1234800, 529200])]
theorem A01_grid_test : gridNum A01.depth A01.num A01.den ++ [6] = [0,2,3,4,6] := by rfl
theorem A01_input_test : A01.tree = .leaf [(2,10000000)] := by rfl
theorem A01_dp_test : (runRows (firstRow 5) A01inputs)[4]? = some (some 9261000) := by rfl
theorem A01_budget_test : (58212000 + 9261000 : Int) * 2000 ≤ 67 * 2095632000 := by norm_num
end LongCert


#print axioms LongCert.A01_grid_test
#check LongCert.A01_grid_test

#print axioms LongCert.A01_input_test
#check LongCert.A01_input_test

#print axioms LongCert.A01_dp_test
#check LongCert.A01_dp_test

#print axioms LongCert.A01_budget_test
#check LongCert.A01_budget_test
