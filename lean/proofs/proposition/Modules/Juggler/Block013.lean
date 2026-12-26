import Juggler.Descent

namespace Juggler.Block013

private theorem checked1 : oddBlock 11 106497 = true := by decide +kernel
private theorem checked2 : oddBlock 11 108545 = true := by decide +kernel
private theorem checked3 : oddBlock 11 110593 = true := by decide +kernel
private theorem checked4 : oddBlock 11 112641 = true := by decide +kernel

theorem covered (i : Nat) (lo : 106497 ≤ i) (hi : i < 114689) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 110593
  ·
    by_cases cut1_2 : i < 108545
    ·
      exact oddBlockSound 11 106497 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 108545 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 112641
    ·
      exact oddBlockSound 11 110593 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 112641 checked4 i (by omega) (by omega)

end Juggler.Block013
