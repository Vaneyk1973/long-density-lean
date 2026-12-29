import DPSixScore
namespace LongReplay.Six

theorem merge {l : List (List ℕ)} {i k : ℕ}
    (h : (l.take i).all check = true) (h' : ((l.drop i).take k).all check = true) :
    (l.take (i+k)).all check = true := by
  rw [List.take_add, List.all_append, h, h']; rfl

theorem done {l : List (List ℕ)} {i : ℕ}
    (hc : l.length = i) (h : (l.take i).all check = true) :
    l.all check = true := by rwa [List.take_of_length_le hc.le] at h

end LongReplay.Six
