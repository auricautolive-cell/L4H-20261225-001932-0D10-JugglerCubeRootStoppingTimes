import Juggler.Descent

namespace Juggler.Block201

private theorem checked1 : oddBlock 11 1646593 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1648641 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1650689 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1652737 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1646593 ≤ i) (hi : i < 1654785) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1650689
  ·
    by_cases cut1_2 : i < 1648641
    ·
      exact oddBlockSound 11 1646593 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1648641 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1652737
    ·
      exact oddBlockSound 11 1650689 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1652737 checked4 i (by omega) (by omega)

end Juggler.Block201
