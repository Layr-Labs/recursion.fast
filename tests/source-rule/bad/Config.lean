/- Fixture (never compiled): configuration items whose values `linarith` evaluates as code and runs
(`tests/source-rule/ConfigSweep.lean`), however written. -/
example : (1 : ℚ) < 2 := by linarith (config := { discharger := pure () })  -- REJECT
example : (1 : ℚ) < 2 := by linarith (oracle := ⟨fun _ _ => failure⟩)  -- REJECT
example : (1 : ℚ) < 2 := by linarith (preprocessors := [])  -- REJECT
example : (1 : ℚ) < 2 := by nlinarith ( /- c -/ config.discharger := pure ())  -- REJECT
example : (1 : ℚ) < 2 := by linarith («config» := {})  -- REJECT
example : (1 : ℚ) < 2 := by linarith (oracle -- REJECT
  := ⟨fun _ _ => failure⟩)
example : (1 : ℚ) < 2 := by linarith (config-- REJECT
  := {})
example : (1 : ℚ) < 2 := by linarith (oracle-- a b -- REJECT
  := ⟨fun _ _ => failure⟩)
example : (1 : ℚ) < 2 := by linarith (config.x-- c -- REJECT
  := 1)
