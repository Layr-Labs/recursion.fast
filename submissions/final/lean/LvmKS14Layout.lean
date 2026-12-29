import LvmSchedule
import LvmLayout
set_option autoImplicit false
namespace Lvm
def ksXLog (p:Params):Nat:=if p.ksLog≤p.recRowsLog then p.ksLog - 4 else p.recRowsLog
def ksSplit (p:Params):Nat:=2 ^ p.ksLog - 2 ^ ksXLog p
theorem ksXLog_P20:ksXLog P20=9:=by decide
theorem ksSplit_P20:ksSplit P20=7680:=by decide
theorem ksXLog_P8:ksXLog P8=10:=by decide
theorem ksSplit_P8:ksSplit P8=15360:=by decide
namespace CMain
def ksYW20 (l i:Nat):Nat:=ksOff20 + 2 ^ P20.ksLog * (50 + l) + i
def ksXW20 (l i:Nat):Nat:=xOff20 + l * 2 ^ P20.recRowsLog + i
def sW20 (c i:Nat):Nat:=sOff20 + c * 2 ^ P20.recRowsLog + i
theorem ksYW20_eq (l i:Nat):ksYW20 l i=5242880 + 8192 * (50 + l) + i:=rfl
theorem ksXW20_eq (l i:Nat):ksXW20 l i=5774848 + l * 16384 + i:=rfl
theorem sW20_eq (c i:Nat):sW20 c i=5767168 + c * 16384 + i:=rfl
end CMain
end Lvm
