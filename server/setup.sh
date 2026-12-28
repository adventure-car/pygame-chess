#!/bin/bash
# Installs (or updates) the Pygame Chess server on an Ubuntu / Debian machine such as an AWS Lightsail instance.
#   curl -fsSL https://raw.githubusercontent.com/adventure-car/pygame-chess/main/server/setup.sh | sudo bash
set -euo pipefail
REPO=https://github.com/adventure-car/pygame-chess
[ "$(id -u)" = 0 ] || { echo "Run it with sudo"; exit 1; }
command -v git >/dev/null && command -v python3 >/dev/null || { apt-get update -q && apt-get install -yq git python3; }
id chess >/dev/null 2>&1 || useradd --system --home /var/lib/pygame-chess --shell /usr/sbin/nologin chess
mkdir -p /var/lib/pygame-chess && chown chess:chess /var/lib/pygame-chess && chmod 700 /var/lib/pygame-chess
if [ -d /opt/pygame-chess/.git ]; then git -C /opt/pygame-chess pull -q --ff-only; else git clone -q --depth 1 "$REPO" /opt/pygame-chess; fi
cp /opt/pygame-chess/server/pygame-chess.service /etc/systemd/system/pygame-chess.service
systemctl daemon-reload
systemctl enable -q pygame-chess
systemctl restart pygame-chess
sleep 2
systemctl --no-pager --lines 0 status pygame-chess | head -3
IP=$(curl -fsS -m 5 https://checkip.amazonaws.com 2>/dev/null || hostname -I | awk '{print $1}')
echo
echo "Pygame Chess server is running.  Players put this in Settings -> Online server:  $IP"
echo "Admin page (daily puzzles):  http://$IP/admin"
echo "Admin password:  $(cat /var/lib/pygame-chess/admin_password.txt 2>/dev/null || echo 'set by CHESS_ADMIN_PASSWORD')"
