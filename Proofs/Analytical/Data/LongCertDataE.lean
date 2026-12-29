import LongCertBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace LongCert
def E01 : Row := ⟨3,20,3,10,(.leaf [(1,10000000)])⟩
theorem E01_count : E01.tree.count = 1 := by rfl
theorem E01_shape : E01.tree.valid E01.height = true := by rfl
def E02 : Row := ⟨9,40,3,10,(.leaf [(1,6506849),(2,1857629),(3,1635521)])⟩
theorem E02_count : E02.tree.count = 1 := by rfl
theorem E02_shape : E02.tree.valid E02.height = true := by rfl
def E03 : Row := ⟨21,80,3,10,(.node 1 1 (.node 2 3 (.leaf [(1,3529412),(2,2272727),(3,866310),(4,3331551)]) (.leaf [(1,3529412),(2,6470588)])) (.leaf [(1,10000000)]))⟩
theorem E03_count : E03.tree.count = 3 := by rfl
theorem E03_shape : E03.tree.valid E03.height = true := by rfl
def E04 : Row := ⟨9,32,3,10,(.node 1 1 (.node 2 3 (.leaf [(1,3599606),(2,2154844),(3,877085),(4,3368466)]) (.leaf [(1,3599606),(2,6400394)])) (.leaf [(1,10000000)]))⟩
theorem E04_count : E04.tree.count = 3 := by rfl
theorem E04_shape : E04.tree.valid E04.height = true := by rfl
def E05 : Row := ⟨3,10,5,24,(.node 1 5 (.node 2 17 (.node 3 12 (.leaf [(1,3706468),(2,693397),(3,3415152),(4,1870164),(8,314820)]) (.leaf [(1,3706468),(2,3132113),(3,3053336),(4,108083)])) (.leaf [(1,3706468),(2,6293532)])) (.leaf [(1,10000000)]))⟩
theorem E05_count : E05.tree.count = 4 := by rfl
theorem E05_shape : E05.tree.valid E05.height = true := by rfl
end LongCert


#print axioms LongCert.E01_count
#check LongCert.E01_count

#print axioms LongCert.E01_shape
#check LongCert.E01_shape

#print axioms LongCert.E02_count
#check LongCert.E02_count

#print axioms LongCert.E02_shape
#check LongCert.E02_shape

#print axioms LongCert.E03_count
#check LongCert.E03_count

#print axioms LongCert.E03_shape
#check LongCert.E03_shape

#print axioms LongCert.E04_count
#check LongCert.E04_count

#print axioms LongCert.E04_shape
#check LongCert.E04_shape

#print axioms LongCert.E05_count
#check LongCert.E05_count

#print axioms LongCert.E05_shape
#check LongCert.E05_shape
