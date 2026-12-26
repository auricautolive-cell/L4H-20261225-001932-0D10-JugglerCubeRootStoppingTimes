import Juggler.Descent

namespace Juggler.Block305

private theorem checked1 : oddBlock 11 2498561 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2500609 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2502657 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2504705 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2498561 ≤ i) (hi : i < 2506753) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2502657
  ·
    by_cases cut1_2 : i < 2500609
    ·
      exact oddBlockSound 11 2498561 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2500609 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2504705
    ·
      exact oddBlockSound 11 2502657 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2504705 checked4 i (by omega) (by omega)

end Juggler.Block305
