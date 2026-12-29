import LongCertBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace LongCert
def C01 : Row := ⟨1,8,3,10,(.leaf [(1,10000000)])⟩
theorem C01_count : C01.tree.count = 1 := by rfl
theorem C01_shape : C01.tree.valid C01.height = true := by rfl
def C02 : Row := ⟨3,16,3,10,(.leaf [(1,5692308),(2,2313929),(4,1993763)])⟩
theorem C02_count : C02.tree.count = 1 := by rfl
theorem C02_shape : C02.tree.valid C02.height = true := by rfl
def C03 : Row := ⟨5,24,3,10,(.leaf [(1,6060606),(2,1977607),(4,1961787)])⟩
theorem C03_count : C03.tree.count = 1 := by rfl
theorem C03_shape : C03.tree.valid C03.height = true := by rfl
def C04 : Row := ⟨11,48,3,10,(.leaf [(1,6804124),(2,2182275),(4,1013601)])⟩
theorem C04_count : C04.tree.count = 1 := by rfl
theorem C04_shape : C04.tree.valid C04.height = true := by rfl
def C05 : Row := ⟨1,4,3,10,(.node 1 1 (.leaf [(1,3529412),(2,4088235),(3,2382353)]) (.leaf [(1,10000000)]))⟩
theorem C05_count : C05.tree.count = 2 := by rfl
theorem C05_shape : C05.tree.valid C05.height = true := by rfl
def C06 : Row := ⟨13,48,3,10,(.node 1 1 (.node 2 3 (.leaf [(1,3529412),(2,2272727),(3,866310),(4,3331551)]) (.leaf [(1,3529412),(2,6470588)])) (.leaf [(1,10000000)]))⟩
theorem C06_count : C06.tree.count = 3 := by rfl
theorem C06_shape : C06.tree.valid C06.height = true := by rfl
def C07 : Row := ⟨7,24,3,10,(.node 1 1 (.node 2 3 (.leaf [(1,3646865),(2,2077239),(3,887508),(4,3388388)]) (.leaf [(1,3646865),(2,6353135)])) (.leaf [(1,10000000)]))⟩
theorem C07_count : C07.tree.count = 3 := by rfl
theorem C07_shape : C07.tree.valid C07.height = true := by rfl
def C08 : Row := ⟨5,16,3,10,(.node 1 1 (.node 2 5 (.leaf [(1,3766667),(2,2998820),(4,3234513)]) (.leaf [(1,3766667),(2,6233333)])) (.leaf [(1,9707904),(2,292096)]))⟩
theorem C08_count : C08.tree.count = 3 := by rfl
theorem C08_shape : C08.tree.valid C08.height = true := by rfl
def C09 : Row := ⟨31,96,3,10,(.node 1 1 (.node 2 5 (.node 3 4 (.leaf [(1,3794872),(2,2479923),(4,3680176),(8,45030)]) (.leaf [(1,3794872),(2,3181701),(3,3023427)])) (.leaf [(1,3794872),(2,6205128)])) (.leaf [(1,9711286),(2,288714)]))⟩
theorem C09_count : C09.tree.count = 4 := by rfl
theorem C09_shape : C09.tree.valid C09.height = true := by rfl
def C10 : Row := ⟨21,64,3,10,(.node 1 1 (.node 2 5 (.node 3 4 (.leaf [(1,3841516),(2,2406179),(4,3550074),(8,202231)]) (.leaf [(1,3841516),(2,3086299),(3,1321380),(4,1750805)])) (.leaf [(1,3841516),(2,6158484)])) (.node 1 3 (.leaf [(1,8252688),(2,1747312)]) (.leaf [(1,10000000)])))⟩
theorem C10_count : C10.tree.count = 5 := by rfl
theorem C10_shape : C10.tree.valid C10.height = true := by rfl
def C11 : Row := ⟨127,384,3,10,(.node 1 2 (.node 2 5 (.node 1 1 (.node 3 4 (.leaf [(1,3865110),(2,2369644),(4,3485869),(8,279377)]) (.leaf [(1,3865110),(2,3038805),(3,1308208),(4,1787876)])) (.leaf [(1,10000000)])) (.node 1 1 (.leaf [(1,3865110),(2,6134890)]) (.leaf [(1,8293651),(2,1706349)]))) (.leaf [(1,10000000)]))⟩
theorem C11_count : C11.tree.count = 6 := by rfl
theorem C11_shape : C11.tree.valid C11.height = true := by rfl
def C12 : Row := ⟨85,256,3,10,(.node 1 2 (.node 2 5 (.node 1 1 (.node 3 5 (.leaf [(1,3876976),(2,2351460),(4,3453976),(8,317587)]) (.leaf [(1,3876976),(2,3015111),(3,3107912)])) (.leaf [(1,10000000)])) (.node 1 1 (.leaf [(1,3876976),(2,6123024)]) (.leaf [(1,8313648),(2,1686352)]))) (.leaf [(1,10000000)]))⟩
theorem C12_count : C12.tree.count = 6 := by rfl
theorem C12_shape : C12.tree.valid C12.height = true := by rfl
def C13 : Row := ⟨511,1536,3,10,(.node 1 2 (.node 2 5 (.node 1 1 (.node 3 5 (.leaf [(1,3882927),(2,2342390),(4,3438082),(8,336602)]) (.leaf [(1,3882927),(2,3003278),(3,3113795)])) (.leaf [(1,10000000)])) (.node 1 1 (.leaf [(1,3882927),(2,6117073)]) (.leaf [(1,8323529),(2,1676471)]))) (.leaf [(1,10000000)]))⟩
theorem C13_count : C13.tree.count = 6 := by rfl
theorem C13_shape : C13.tree.valid C13.height = true := by rfl
def C14 : Row := ⟨341,1024,3,10,(.node 1 2 (.node 2 5 (.node 1 1 (.leaf [(1,3885906),(2,2782973),(4,3331121)]) (.leaf [(1,10000000)])) (.node 1 1 (.leaf [(1,3885906),(2,6114094)]) (.leaf [(1,8328441),(2,1671559)]))) (.leaf [(1,10000000)]))⟩
theorem C14_count : C14.tree.count = 5 := by rfl
theorem C14_shape : C14.tree.valid C14.height = true := by rfl
def C15 : Row := ⟨1,3,3,10,(.node 1 2 (.node 2 5 (.node 1 1 (.leaf [(1,3887397),(2,2780375),(4,3332228)]) (.leaf [(1,10000000)])) (.node 1 1 (.leaf [(1,3887397),(2,6112603)]) (.leaf [(1,8330890),(2,1669110)]))) (.leaf [(1,10000000)]))⟩
theorem C15_count : C15.tree.count = 5 := by rfl
theorem C15_shape : C15.tree.valid C15.height = true := by rfl
end LongCert


#print axioms LongCert.C01_count
#check LongCert.C01_count

#print axioms LongCert.C01_shape
#check LongCert.C01_shape

#print axioms LongCert.C02_count
#check LongCert.C02_count

#print axioms LongCert.C02_shape
#check LongCert.C02_shape

#print axioms LongCert.C03_count
#check LongCert.C03_count

#print axioms LongCert.C03_shape
#check LongCert.C03_shape

#print axioms LongCert.C04_count
#check LongCert.C04_count

#print axioms LongCert.C04_shape
#check LongCert.C04_shape

#print axioms LongCert.C05_count
#check LongCert.C05_count

#print axioms LongCert.C05_shape
#check LongCert.C05_shape

#print axioms LongCert.C06_count
#check LongCert.C06_count

#print axioms LongCert.C06_shape
#check LongCert.C06_shape

#print axioms LongCert.C07_count
#check LongCert.C07_count

#print axioms LongCert.C07_shape
#check LongCert.C07_shape

#print axioms LongCert.C08_count
#check LongCert.C08_count

#print axioms LongCert.C08_shape
#check LongCert.C08_shape

#print axioms LongCert.C09_count
#check LongCert.C09_count

#print axioms LongCert.C09_shape
#check LongCert.C09_shape

#print axioms LongCert.C10_count
#check LongCert.C10_count

#print axioms LongCert.C10_shape
#check LongCert.C10_shape

#print axioms LongCert.C11_count
#check LongCert.C11_count

#print axioms LongCert.C11_shape
#check LongCert.C11_shape

#print axioms LongCert.C12_count
#check LongCert.C12_count

#print axioms LongCert.C12_shape
#check LongCert.C12_shape

#print axioms LongCert.C13_count
#check LongCert.C13_count

#print axioms LongCert.C13_shape
#check LongCert.C13_shape

#print axioms LongCert.C14_count
#check LongCert.C14_count

#print axioms LongCert.C14_shape
#check LongCert.C14_shape

#print axioms LongCert.C15_count
#check LongCert.C15_count

#print axioms LongCert.C15_shape
#check LongCert.C15_shape
