import Juggler.Descent

namespace Juggler.Block170

private theorem checked1 : oddBlock 11 1392641 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1394689 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1396737 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1398785 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1392641 ≤ i) (hi : i < 1400833) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1396737
  ·
    by_cases cut1_2 : i < 1394689
    ·
      exact oddBlockSound 11 1392641 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1394689 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1398785
    ·
      exact oddBlockSound 11 1396737 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1398785 checked4 i (by omega) (by omega)

end Juggler.Block170
