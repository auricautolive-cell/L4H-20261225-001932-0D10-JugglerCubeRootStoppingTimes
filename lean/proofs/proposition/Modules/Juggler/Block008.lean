import Juggler.Descent

namespace Juggler.Block008

private theorem checked1 : oddBlock 11 65537 = true := by decide +kernel
private theorem checked2 : oddBlock 11 67585 = true := by decide +kernel
private theorem checked3 : oddBlock 11 69633 = true := by decide +kernel
private theorem checked4 : oddBlock 11 71681 = true := by decide +kernel

theorem covered (i : Nat) (lo : 65537 ≤ i) (hi : i < 73729) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 69633
  ·
    by_cases cut1_2 : i < 67585
    ·
      exact oddBlockSound 11 65537 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 67585 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 71681
    ·
      exact oddBlockSound 11 69633 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 71681 checked4 i (by omega) (by omega)

end Juggler.Block008
