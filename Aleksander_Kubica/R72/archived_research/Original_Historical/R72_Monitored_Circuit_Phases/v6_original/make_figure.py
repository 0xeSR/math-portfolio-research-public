import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle, FancyBboxPatch
fig, ax = plt.subplots(figsize=(7.2,3.4))
ax.set_aspect("equal"); ax.set_xlim(-.2,9.3); ax.set_ylim(-1,4.2); ax.axis("off")
for i in range(4):
    for j in range(4):
        black=(i+j)%2==0
        ax.add_patch(Rectangle((i,j),1,1,facecolor="#dceaf8" if black else "white",edgecolor="#8b98a4",lw=.7))
        ax.add_patch(Circle((i+.5,j+.5),.075,facecolor="#24598d" if black else "white",edgecolor="#24598d",lw=1))
ax.add_patch(Rectangle((2,2),1,1,fill=False,edgecolor="#24598d",lw=2))
ax.annotate("", xy=(5.65,2.5),xytext=(4.25,2.5),arrowprops={"arrowstyle":"->","lw":1.5,"color":"#35465a"})
ax.text(4.95,2.75,"absorb",ha="center",fontsize=10)
cx,cy=7.4,2.05
for i,(dx,dy) in enumerate([(.93,.93),(-.93,.93),(-.93,-.93),(.93,-.93)],1):
    ax.plot([cx,cx+dx],[cy,cy+dy],color="#35465a",lw=1.6)
    ax.add_patch(Circle((cx+dx,cy+dy),.19,facecolor="white",edgecolor="#35465a",lw=1.2,zorder=3))
    ax.text(cx+dx,cy+dy,str(i),ha="center",va="center",fontsize=9,zorder=4)
ax.add_patch(FancyBboxPatch((cx-.65,cy-.4),1.3,.8,boxstyle="round,pad=.02,rounding_size=.12",facecolor="#dceaf8",edgecolor="#24598d",lw=1.4,zorder=5))
ax.text(cx,cy,r"$\phi_v$",ha="center",va="center",fontsize=14,zorder=6)
ax.text(2,-.36,"Black dual plaquettes\npartition edges",ha="center",va="top",fontsize=10)
ax.text(cx,-.36,"Normalized resource\non neighboring ports",ha="center",va="top",fontsize=10)
fig.savefig("checkerboard_resource.pdf",bbox_inches="tight",pad_inches=.12)
