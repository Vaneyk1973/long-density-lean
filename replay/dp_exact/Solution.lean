import DPProof
theorem LongCertificateAudit.checked : ∀ (m : LongReplay.Rows) (w : ℕ) (v o s a b : ℤ),
  0 < w → LongReplay.Verified m w v o s a b → LongReplay.PrefixOK m w v := by
  exact @LongReplay.dp_sound
#print axioms LongCertificateAudit.checked
