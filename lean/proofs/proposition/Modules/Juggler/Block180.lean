import Juggler.Descent

namespace Juggler.Block180

private theorem checked1 : oddBlock 11 1474561 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1476609 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1478657 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1480705 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1474561 ≤ i) (hi : i < 1482753) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1478657
  ·
    by_cases cut1_2 : i < 1476609
    ·
      exact oddBlockSound 11 1474561 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1476609 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1480705
    ·
      exact oddBlockSound 11 1478657 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1480705 checked4 i (by omega) (by omega)

end Juggler.Block180
