import Juggler.Descent

namespace Juggler.Block205

private theorem checked1 : oddBlock 11 1679361 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1681409 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1683457 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1685505 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1679361 ≤ i) (hi : i < 1687553) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1683457
  ·
    by_cases cut1_2 : i < 1681409
    ·
      exact oddBlockSound 11 1679361 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1681409 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1685505
    ·
      exact oddBlockSound 11 1683457 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1685505 checked4 i (by omega) (by omega)

end Juggler.Block205
